module

/- Attributed source port of BatchedGeneralQRemainderEntriesWork; original pinned source SHA256 ca6e5694373c038da587807e6f1a3351fdabb9f347a38aba4372f280bdb7b278. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderSettingsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedOrdinaryRowPaddingWork

@[expose] public section

/-! Executed fixed call adapters. Each adapter charges its own metadata
instructions and the sequence jump; all source polynomials are read from
the ordinary words at entry, and physical memory frames are retained. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderEntries
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderAllocation NLAFFTClientBatchedGeneralQRemainderSettings
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

def paddingEntry (p : Padding) : Program :=
  sequenceProgram (program (paddingAssignments p)) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram

def productEntry (p : Product) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (program (productAssignments p)) (NLAFFTClientBatchedScalarColumnProductExecution.program K scheme)

def subtractionEntry : Program :=
  sequenceProgram (program subtractionAssignments) NLARealWordSubtract.subtractProgram

theorem paddingEntry_correct (p : Padding) (L : Layout) (qbase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : Cached L qbase s)
    (hBefore : paddingSource p L qbase+2*(paddingRows p L*paddingCount p L+paddingCount p L)
      ≤ paddingOutput p L qbase) (hCount : paddingCount p L ≤ count L) :
    ∃ ticks t,execute (paddingEntry p) ticks s=some t ∧ Halted (paddingEntry p) t ∧
      ticks ≤ paddingRows p L*(8*count L+12*paddingCount p L+41)+67 ∧ Cached L qbase t ∧
      Rows t.memory (paddingOutput p L qbase) (paddingRows p L) (count L)
        (fun row=>rowPolynomial s.memory (paddingSource p L qbase) (paddingCount p L) row) ∧
      (∀ z,z<paddingOutput p L qbase ∨ paddingOutput p L qbase+2*count L*paddingRows p L ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run (paddingAssignments p) s
  obtain ⟨ea,ha,_⟩:=program_correct (paddingAssignments p) s hp
  obtain ⟨a0,a1,a2,a3,a15,a16⟩:=padding_values p L qbase s hc
  obtain ⟨tb,b,eb,hb,cb,_b0,_b2,_b15,_b16,rows,mb,ib,rb⟩:=
    NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram_correct (paddingRows p L) (paddingCount p L)
      (count L) 0 (paddingSource p L qbase) (paddingOutput p L qbase)
      {a with pc:=0} rfl a0 a1 a2 a3 a15 a16 hBefore (by simpa only [Nat.zero_add] using hCount)
  let t:=relocateState (program (paddingAssignments p)).length b
  have he:=execute_sequence (program (paddingAssignments p)) NLAFFTClientBatchedOrdinaryRowPadding.rowPaddingProgram
    s a b 6 tb (by simpa only [padding_length] using ea) ha eb
  have ct : Cached L qbase t:=cached_transfer L qbase s t hc
    (fun i hi=>(ib i (by omega)).trans (padding_high p s i hi))
  refine ⟨6+1+tb,t,he,halted_sequence _ _ b hb,by omega,ct,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory,pow_zero,one_mul] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory (paddingAssignments p) s) z)
  · intro i hi
    exact (ib i (by omega)).trans (padding_high p s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals (paddingAssignments p) s) i)

theorem productEntry_correct (p : Product) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (qbase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : Cached L qbase s) (hDomain : ProductDomain (productLayout p L qbase)) :
    let P:=productLayout p L qbase
    ∃ ticks t,execute (productEntry p K scheme) ticks s=some t ∧ Halted (productEntry p K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedScalarColumnProductExecution.clock K q R P+9 ∧ Cached L qbase t ∧
      (∀ row<P.rows,∀ k<P.keep,NLAPolynomialDegree.readComplex t.memory P.output (row*P.keep+k)=
        (NLAFFTClientBatchedScalarColumnProductData.productPolynomial P s.memory row).coeff k) ∧
      (∀ z,(z<P.output ∨ P.output+2*(P.rows*P.keep) ≤ z) →
        (z<P.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R
          (NLAFFTClientBatchedScalarColumnProductData.gridLayout P) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let P:=productLayout p L qbase
  let a:=run (productAssignments p) s
  obtain ⟨ea,ha,_⟩:=program_correct (productAssignments p) s hp
  have ia0:=product_values p L qbase s hc
  have ia : NLAFFTClientBatchedScalarColumnProductData.Inputs P {a with pc:=0}:=
    ⟨ia0.rows_eq,ia0.inner_eq,ia0.count_eq,ia0.keep_eq,ia0.left_eq,ia0.right_eq,ia0.output_eq,ia0.arena_eq⟩
  obtain ⟨hKeep,hLeft,hRight,hBefore,hLeftInput,hRightInput⟩:=hDomain
  obtain ⟨tb,b,eb,hb,cb,_b0,_b2,_b15,_b16,words,mb,ib,rb⟩:=
    NLAFFTClientBatchedScalarColumnProductExecution.program_correct K scheme hK hq P {a with pc:=0}
      rfl ia hKeep hLeft hRight hBefore hLeftInput hRightInput
  let t:=relocateState (program (productAssignments p)).length b
  have he:=execute_sequence (program (productAssignments p)) (NLAFFTClientBatchedScalarColumnProductExecution.program K scheme)
    s a b 8 tb (by simpa only [product_length] using ea) ha eb
  have ct : Cached L qbase t:=cached_transfer L qbase s t hc
    (fun i hi=>(ib i (by omega)).trans (product_high p s i hi))
  refine ⟨8+1+tb,t,he,halted_sequence _ _ b hb,?_,ct,?_,?_,?_,?_⟩
  · change 8+1+tb ≤ NLAFFTClientBatchedScalarColumnProductExecution.clock K q R P+9
    omega
  · simpa only [t,relocateState,a,run_memory] using words
  · intro z hz hs
    exact (mb z hz hs).trans (congrFun (run_memory (productAssignments p) s) z)
  · intro i hi
    exact (ib i (by omega)).trans (product_high p s i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals (productAssignments p) s) i)

theorem subtractionEntry_correct (L : Layout) (qbase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : Cached L qbase s) :
    ∃ ticks t,execute subtractionEntry ticks s=some t ∧ Halted subtractionEntry t ∧
      ticks ≤ 18*(L.rhs*count L)+12 ∧ Cached L qbase t ∧
      (∀ k<L.rhs*count L,NLAPolynomialDegree.readComplex t.memory (resultBase L qbase) k=
        NLAPolynomialDegree.readComplex s.memory (firstBase L qbase) k-
          NLAPolynomialDegree.readComplex s.memory (secondBase L qbase) k) ∧
      (∀ z,z<resultBase L qbase ∨ resultBase L qbase+2*(L.rhs*count L) ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run subtractionAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct subtractionAssignments s hp
  obtain ⟨a0,a15,a16,a17⟩:=subtraction_values L qbase s hc
  obtain ⟨hLeft,hRight⟩:=subtraction_domain L qbase
  obtain ⟨tb,b,eb,hb,cb,words,mb,_bn,ib,rb⟩:=NLAFFTClientBatchedGeneralQWordSubtract.subtract_complex_correct
    (L.rhs*count L) (firstBase L qbase) (secondBase L qbase) (resultBase L qbase)
    {a with pc:=0} rfl a0 a15 a16 a17 (Or.inr hLeft) (Or.inr hRight)
  let t:=relocateState (program subtractionAssignments).length b
  have he:=execute_sequence (program subtractionAssignments) NLARealWordSubtract.subtractProgram s a b 4 tb
    (by simpa only [subtraction_length] using ea) ha eb
  have ct : Cached L qbase t:=cached_transfer L qbase s t hc
    (fun i hi=>(ib i (by omega)).trans (subtraction_high s i hi))
  refine ⟨4+1+tb,t,he,halted_sequence _ _ b hb,by omega,ct,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory] using words
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory subtractionAssignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (subtraction_high s i (by omega))
  · intro i hi
    exact (rb i (by omega)).trans (congrFun (run_reals subtractionAssignments s) i)

end NLAFFTClientBatchedGeneralQRemainderEntries
