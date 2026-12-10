module

/- Attributed source port of BatchedScalarColumnProductExecutionWork; original pinned source SHA256 bfd80f1043f79095a51a07be02396c8f386f9adca01c52024704fcbf56f0ed1e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductDataWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedScalarColumnProductExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedScalarColumnProductData
variable {q R : ℕ}

def program (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (NLANaturalIndexCode.program assignments)
    (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme)

def clock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (gridLayout L)+12

theorem program_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s)
    (hKeep : L.keep ≤ 2*L.count+1)
    (hLeft : L.left+2*(L.rows*(L.inner*L.count)+L.inner*L.count+L.count) ≤ L.arena)
    (hRight : L.right+2*(L.inner*L.count+2*L.count) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*L.keep+2*L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.count) ≤ L.output)
    (hRightInput : L.right+2*(L.inner*L.count) ≤ L.output) :
    ∃ ticks t,execute (program K scheme) ticks s=some t ∧ Halted (program K scheme) t ∧
      ticks ≤ clock K q R L ∧ t.indices 0=L.rows ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=L.output+2*(L.rows*L.keep) ∧
      (∀ row<L.rows,∀ k<L.keep,NLAPolynomialDegree.readComplex t.memory L.output (row*L.keep+k)=
        (productPolynomial L s.memory row).coeff k) ∧
      (∀ z,(z<L.output ∨ L.output+2*(L.rows*L.keep) ≤ z) →
        (z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (gridLayout L) ≤ z) →
          t.memory z=s.memory z) ∧
      (∀ i,28310 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run assignments s
  obtain ⟨ea,ha,_pa⟩:=NLANaturalIndexCode.program_correct assignments s hpc
  have ia : NLAFFTClientPolynomialTallSkinnyData.Inputs (gridLayout L) {a with pc:=0} := by
    have h:=grid_inputs L s hi
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16,h17,h18⟩
  obtain ⟨tt,b,eb,hb,_pb,ct,ub,b0,_b1,b2,b15,b16,mb,ib,rb⟩:=
    NLAFFTClientPolynomialTallSkinnyCorrectness.tallSkinnyProgram_correct K scheme hK hq (gridLayout L)
      {a with pc:=0} rfl ia (by change 0<(1:ℕ);decide) (by change (1:ℕ) ≤ 1;decide) hKeep hLeft
      (by simpa [gridLayout,NLAFFTClientPolynomialTallSkinnyData.rightStride,Nat.two_mul,Nat.add_assoc] using hRight)
      (by simpa [gridLayout,Nat.mul_one,Nat.two_mul,Nat.add_assoc] using hBefore) hLeftInput
      (by simpa [gridLayout,Nat.mul_one] using hRightInput)
  let t:=relocateState (NLANaturalIndexCode.program assignments).length b
  have he:=execute_sequence (NLANaturalIndexCode.program assignments)
    (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme) s a b 11 tt
      (by simpa only [assignment_length] using ea) ha eb
  have ht : Halted (program K scheme) t := halted_sequence _ _ b hb
  refine ⟨11+1+tt,t,he,ht,by dsimp only [clock];omega,b0,b2,b15,?_,?_,?_,?_,?_⟩
  · simpa [t,relocateState,gridLayout,NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
      NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride] using b16
  · intro row hr k hk
    have h:=ub row hr 0 (by change 0<(1:ℕ);decide) k hk
    simp only [a,run_memory,product_view] at h
    simpa [t,relocateState,NLAPolynomialDegree.readComplex,NLAPolynomialTileAccumulateState.coefficient,gridLayout] using h
  · intro z hz ha
    exact (mb z (by simpa [gridLayout,NLAFFTClientPolynomialTallSkinnyData.outputEnd,
      NLAFFTClientPolynomialTallSkinnyData.outputWords,NLAFFTClientPolynomialTallSkinnyData.outputCount,
      NLAFFTClientPolynomialTallSkinnyData.outputStride] using hz) ha).trans (congrFun (run_memory assignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setup_high s i hi)
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals assignments s) i)

end NLAFFTClientBatchedScalarColumnProductExecution
