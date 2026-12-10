module

/- Attributed source port of BatchedCoreStoppedIterationWork; original pinned source SHA256 baae3b2769efedc65babbd391e6318b2de769d0becb9a1a326f5828e28cc973b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLowerCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCrossCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootLeafWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSlotInputsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRowsTransferWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSplitIdentityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedIteration
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedControl
open NLAFFTClientBatchedCoreStoppedControlFrames NLAFFTClientBatchedCoreStoppedRootStorage NLAFFTClientBatchedCoreStoppedSlotRead
open NLAFFTClientBatchedCoreStoppedRootLeaf NLAFFTClientBatchedCoreStoppedSlotInputs NLAFFTClientBatchedCoreStoppedRowsTransfer
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientBatchedCoreCrossPackingCoefficient
open NLAFFTClientBatchedCoreLeafRepackAlgebra NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

theorem iteration_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (level g h shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 1)
    (hc : Progress L level g (2*h) shift vs ws s)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hRun : 2*g<L.alpha)
    (hl : level+2 ≤ L.halfPrecision+2) (hs : SourcePositions L level vs ws) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ t.pc=address K scheme 1 ∧
      ticks ≤ NLAFFTClientBatchedCoreSharedLowerExecution.sharedClock K q R (lowerLayout L g h shift vs ws)+
        NLAFFTClientBatchedCoreStoppedCrossCall.crossClock L g h+3*h+28 ∧
      Progress L (level+1) (2*g) h (shift+h) (slotLeft L (level+1)) (slotRight L (level+1)) t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k+
          (sourcePackedLeaf (currentLayout L (2*g) h (shift+h) (slotLeft L (level+1)) (slotRight L (level+1))) t.memory col).coeff k=
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
          (sourcePackedLeaf (currentLayout L g (2*h) shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let u:=guardedState K scheme s
  have eu : execute (stoppedProgram K scheme) 2 s=some u :=guard_execute K scheme s hp
  have pu : u.pc=address K scheme 2 := by
    simp [u,guardedState,hc.channels_eq,hc.root.alpha_eq,hRun]
  have cu : Progress L level g (2*h) shift vs ws u :=guard_progress K scheme L level g (2*h) shift vs ws s hc
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=half_execute K scheme h u pu cu.precision_eq cu.root.zero_eq
  have ca : Progress L level g (2*h) shift vs ws a :=progress_high_frame L level g (2*h) shift vs ws
    1613 u a cu (by decide) ia
  have ma0 : a.memory=s.memory :=ma
  have va:=lower_valid_from_root L v level g h shift vs ws hg hh hm (by omega) hl hs
  obtain ⟨tl,b,eb,pb,cl,cb,hSaved,ub,mb,fb,ib,rb⟩:=NLAFFTClientBatchedCoreStoppedLowerCall.lower_call
    K scheme hK hq L level g h shift vs ws a pa ca ha va
  obtain ⟨hVBefore,hWBefore⟩:=cross_before_next L v level g h vs ws hm hs
  obtain ⟨tc,t,ec,pt,ct,cc,hV,hW,mt,it,rt⟩:=NLAFFTClientBatchedCoreStoppedCrossCall.cross_call
    K scheme L level g h shift vs ws b pb cb hSaved hm hVBefore hWBefore
  have hPrefixB : ∀ z,z<commonBuffer L → b.memory z=s.memory z := by
    intro z hz
    exact (mb z hz).trans (congrFun ma0 z)
  have hPrefix : ∀ z,z<L.buffer → t.memory z=s.memory z := by
    have hp:=original_prefix_of_cross_frame L level g h b.memory t.memory mt
    intro z hz
    exact (hp z hz).trans (hPrefixB z (lt_of_lt_of_le hz (buffer_before_common L)))
  have hOutputBefore : commonBuffer L ≤ L.output := by have h:=v.temporary_before_output;omega
  have hUpper:=upper_memory_of_cross_frame L level g h b.memory t.memory hm hl mt
  have hOutput (col k : ℕ) : NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col k=
      NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L b.memory col k := by
    apply Complex.ext
    · apply hUpper
      change commonBuffer L ≤ L.output+2*(col*L.outputCount+k)
      omega
    · apply hUpper
      change commonBuffer L ≤ L.output+2*(col*L.outputCount+k)+1
      omega
  obtain ⟨hVSpan,hWSpan⟩:=source_spans_from_root L v level g (2*h) vs ws hm (by omega) hs
  have hV' : Rows t.memory (slotLeft L (level+1)) (L.alpha*(2*g)) h
      (leftChild h (fun row=>rowPolynomial s.memory vs (2*h) row)) := by
    have hp : Rows t.memory (slotLeft L (level+1)) (2*(L.alpha*g)) h
        (leftChild h (fun row=>rowPolynomial b.memory vs (2*h) row)) := by
      simpa only [show L.alpha*(2*g)=2*(L.alpha*g) by ring] using hV
    have he:=left_rows_prefix s.memory b.memory t.memory vs (slotLeft L (level+1))
      (L.alpha*g) h (commonBuffer L) hPrefixB hVSpan hp
    simpa only [show 2*(L.alpha*g)=L.alpha*(2*g) by ring] using he
  have hW' : Rows t.memory (slotRight L (level+1)) (L.beta*(2*g)) h
      (rightChild h (fun row=>rowPolynomial s.memory ws (2*h) row)) := by
    have hp : Rows t.memory (slotRight L (level+1)) (2*(L.beta*g)) h
        (rightChild h (fun row=>rowPolynomial b.memory ws (2*h) row)) := by
      simpa only [show L.beta*(2*g)=2*(L.beta*g) by ring] using hW
    have he:=right_rows_prefix s.memory b.memory t.memory ws (slotRight L (level+1))
      (L.beta*g) h (commonBuffer L) hPrefixB hWSpan hp
    simpa only [show 2*(L.beta*g)=L.beta*(2*g) by ring] using he
  have hWeights:=weights_prefix L s.memory t.memory L.buffer hPrefix (original_sources_before L v).1
  refine ⟨2+((3*h+8)+(tl+tc)),t,?_,pt,by omega,cc,?_,hPrefix,?_,?_⟩
  · rw [execute_add,eu,Option.bind_some,execute_add,ea,Option.bind_some,execute_add,eb,Option.bind_some]
    exact ec
  · intro col k hk
    have hu:=ub col k hk
    rw [ma0] at hu
    rw [hOutput col.val k,hu]
    have hs:=NLAFFTClientBatchedCoreStoppedSplitIdentity.cross_source_split L g h shift vs ws
      (slotLeft L (level+1)) (slotRight L (level+1)) s.memory t.memory hWeights hV' hW' col
    have he:=congrArg (fun p : Polynomial ℂ=>p.coeff k) hs
    simp only [Polynomial.coeff_add] at he
    rw [he]
    ring
  · intro i his
    have hgI : u.indices i=s.indices i := by simp [u,guardedState,show i≠26026 by omega]
    exact (it i his).trans ((ib i his).trans ((ia i (by omega)).trans hgI))
  · intro i his
    exact (rt i his).trans ((rb i his).trans (congrFun ra i))

end NLAFFTClientBatchedCoreStoppedIteration
