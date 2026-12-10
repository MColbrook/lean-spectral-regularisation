module

/- Attributed source port of BatchedGeneralQRemainderExecutionWork; original pinned source SHA256 df7c9dc65457cfaf2cbdacbaebbddfb89ff6192d73fdd5acde540492d6723d76. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPrefixWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPaddingWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderProductsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPaddingSourceWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderReturnWork

@[expose] public section

/-! Ordinary monic Q, U/V rows and arbitrary RHS rows execute the entire
weighted remainder pipeline. Every reciprocal, quotient, padding, product,
subtraction, pointer and clock is derived by the actual fixed program. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
open NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderSettings
open NLAFFTClientBatchedGeneralQRemainderPrefix NLAFFTClientBatchedGeneralQRemainderPadding
open NLAFFTClientBatchedGeneralQRemainderProducts NLAFFTClientBatchedGeneralQRemainderProductSource
open NLAFFTClientBatchedGeneralQRemainderReturn NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

def remainderProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (prefixProgram K scheme) (sequenceProgram paddingProgram
    (sequenceProgram (productsProgram K scheme) (program returnAssignments)))

def remainderClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedGeneralQQuotientExecution.quotientClock K q R L+paddingClock L+
    productsClock K q R L (quotientBase L)+68

def outputBase (L : Layout) : ℕ:=resultBase L (quotientBase L)

theorem relocate_indices (offset : ℕ) (s : MachineState) :
    (relocateState offset s).indices=s.indices := by rfl

theorem relocate_registers (offset : ℕ) (s : MachineState) :
    (relocateState offset s).registers=s.registers := by rfl

theorem remainderProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hUS : L.usource+2*(L.width*L.n) ≤ L.base)
    (hVS : L.vsource+2*(L.width*L.n) ≤ L.base) (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base)
    (hWords : ∀ k<L.n+1,NLAPolynomialDegree.readComplex s.memory L.qsource k=Q.coeff k) :
    ∃ ticks t,execute (remainderProgram K scheme) ticks s=some t ∧ Halted (remainderProgram K scheme) t ∧
      ticks ≤ remainderClock K q R L ∧ t.indices 0=L.rhs ∧ t.indices 2=count L ∧
      t.indices 15=outputBase L ∧ t.indices 16=outputBase L+2*(L.rhs*count L) ∧
      (∀ row : Fin L.rhs,rowPolynomial t.memory (outputBase L) (count L) row.val=
        remainderPolynomial L Q s.memory row) ∧
      (∀ z,z<L.base → t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,a,ea,ha,ca,cacheA,wordsA,ma,ia,ra⟩:=prefixProgram_correct K scheme hK hq L Q hQ hDegree
    s hp hi hQS hUS hVS hWS hWords
  have hBase : L.base ≤ quotientBase L:=NLAFFTClientBatchedGeneralQRemainderPlacement.quotient_base_after_input L
  have hRight : L.base ≤ paddedRight L (quotientBase L) := by
    dsimp only [paddedRight,commonBase,quotientEnd]
    omega
  have cacheA0 : NLAFFTClientBatchedGeneralQRemainderAllocation.Cached L (quotientBase L) {a with pc:=0}:=
    cached_transfer L _ a _ cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,cacheB,rowsW,rowsQ,rowsT,mb,ib,rb⟩:=paddingProgram_correct L (quotientBase L)
    {a with pc:=0} rfl cacheA0 hBase hQS hWS
  have qWordsA : ∀ k<L.n+1,NLAPolynomialDegree.readComplex a.memory L.qsource k=Q.coeff k := by
    intro k hk
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix s.memory a.memory L.qsource k L.base ma
      (by omega)).trans (hWords k hk)
  have wpB:=NLAFFTClientBatchedGeneralQRemainderPaddingSource.right_rows L (quotientBase L) s.memory a.memory b.memory ma hWS rowsW
  have qpB:=NLAFFTClientBatchedGeneralQRemainderPaddingSource.modulus_rows L (quotientBase L) Q a.memory b.memory hQ hDegree qWordsA rowsQ
  have tpB:=NLAFFTClientBatchedGeneralQRemainderPaddingSource.quotient_rows L (quotientBase L) Q s.memory a.memory b.memory
    hQ hDegree wordsA rowsT
  have preB : ∀ z,z<L.base → b.memory z=s.memory z := by
    intro z hz
    exact (mb z (lt_of_lt_of_le hz hRight)).trans (ma z hz)
  have cacheB0 : NLAFFTClientBatchedGeneralQRemainderAllocation.Cached L (quotientBase L) {b with pc:=0}:=
    cached_transfer L _ b _ cacheB (fun _ _=>rfl)
  obtain ⟨tc,c,ec,hc,cc,cacheC,wordsC,mc,ic,rc⟩:=productsProgram_correct K scheme hK hq L (quotientBase L) Q
    s.memory {b with pc:=0} rfl cacheB0 hBase hUS hVS preB wpB qpB tpB
  have cacheC0 : NLAFFTClientBatchedGeneralQRemainderAllocation.Cached L (quotientBase L) {c with pc:=0}:=
    cached_transfer L _ c _ cacheC (fun _ _=>rfl)
  let d:=run returnAssignments {c with pc:=0}
  obtain ⟨ed,hd,_⟩:=program_correct returnAssignments {c with pc:=0} rfl
  obtain ⟨d0,d2,d15,d16⟩:=return_values L (quotientBase L) {c with pc:=0} cacheC0
  let last:=relocateState (productsProgram K scheme).length d
  have eLast:=execute_sequence (productsProgram K scheme) (program returnAssignments)
    {b with pc:=0} c d tc 4 ec hc (by simpa only [return_length] using ed)
  have hLast : Halted (sequenceProgram (productsProgram K scheme) (program returnAssignments)) last:=halted_sequence _ _ d hd
  let tail:=relocateState paddingProgram.length last
  have eTail:=execute_sequence paddingProgram (sequenceProgram (productsProgram K scheme) (program returnAssignments))
    {a with pc:=0} b last tb (tc+1+4) eb hb eLast
  have hTail : Halted (sequenceProgram paddingProgram
      (sequenceProgram (productsProgram K scheme) (program returnAssignments))) tail:=halted_sequence _ _ last hLast
  let t:=relocateState (prefixProgram K scheme).length tail
  have eAll:=execute_sequence (prefixProgram K scheme) (sequenceProgram paddingProgram
    (sequenceProgram (productsProgram K scheme) (program returnAssignments))) s a tail ta (tb+1+(tc+1+4)) ea ha eTail
  have hAll : Halted (remainderProgram K scheme) t:=halted_sequence _ _ tail hTail
  have hMemory : t.memory=c.memory:=by simp only [t,tail,last,relocate_memory,d,run_memory]
  have hIndices : t.indices=d.indices:=by simp only [t,tail,last,relocate_indices]
  have hRegisters : t.registers=d.registers:=by simp only [t,tail,last,relocate_registers]
  refine ⟨ta+1+(tb+1+(tc+1+4)),t,eAll,hAll,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [remainderClock]
    omega
  · rw [hIndices]
    exact d0
  · rw [hIndices]
    exact d2
  · rw [hIndices]
    exact d15
  · rw [hIndices]
    exact d16
  · intro row
    apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words t.memory (outputBase L) (count L) row.val _
      (NLAFFTClientBatchedGeneralQRemainderPaddingSource.result_degree L Q s.memory hQ hDegree row)
    intro k hk
    rw [hMemory]
    exact wordsC row k hk
  · intro z hz
    rw [hMemory]
    exact mc z hz
  · intro i hi
    rw [hIndices]
    exact (return_high {c with pc:=0} i hi).trans ((ic i hi).trans ((ib i hi).trans (ia i hi)))
  · intro i hi
    rw [hRegisters]
    exact (congrFun (run_reals returnAssignments {c with pc:=0}) i).trans
      ((rc i hi).trans ((rb i hi).trans (ra i hi)))

end NLAFFTClientBatchedGeneralQRemainderExecution
