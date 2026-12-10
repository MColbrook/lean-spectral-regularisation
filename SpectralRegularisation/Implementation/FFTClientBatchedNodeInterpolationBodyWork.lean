module

/- Attributed source port of BatchedNodeInterpolationBodyWork; original pinned source SHA256 2b70823cf62de2a5958e3332b55bb86422a734a84d42e8d244bf815e233aa353. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationRowWork
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseCopyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientBatchedNodeInterpolationInvariant
open NLAFFTClientBatchedNodeInterpolationControl NLAFFTClientBatchedNodeInterpolationRow

theorem row_polynomial_shift (memory : ℕ → ℝ) (base n row : ℕ) :
    rowPolynomial memory base n row=rowPolynomial memory (base+row*(2*n)) n 0 := by
  apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words memory base n row _ (row_degree _ _ _ _)
  intro k hk
  rw [row_coefficient memory (base+row*(2*n)) n 0 k hk]
  simp only [Nat.zero_mul,Nat.zero_add]
  exact (NLAFFTClientBatchedRowReverseCopy.read_row_address memory base n row k).symm

theorem body_execute (K rows n nodes values output arena row : ℕ) (hK : 32 ≤ K)
    (points : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range n))) (initial s : MachineState)
    (hr : row<rows) (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : values+rows*(2*n) ≤ output)
    (hOutputBefore : output+rows*(2*n) ≤ arena)
    (hPoints : ∀ i<n,readComplex initial.memory nodes i=points i)
    (hp : s.pc=address K 2) (hInv : Invariant K rows n nodes values output arena points initial row s) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧
      ticks ≤ NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+10 ∧
      (batchProgram K)[t.pc]?=some (.indexAdd 34506 34506 34598 (address K 1)) ∧
      t.indices 34506=row ∧ t.indices 34500=rows ∧ t.indices 34598=1 ∧
      Invariant K rows n nodes values output arena points initial (row+1)
        (countedLoopBump t 34506 34598 (address K 1)) := by
  have hOutArena : output ≤ arena:=by omega
  have hPrefix:=input_prefix K rows n nodes values output arena row points initial s hInv hOutArena
  have hEnd:=source_row_before_output rows n values output row hr hValuesBefore
  have hRowEnd:=output_row_before_arena rows n output arena row hr hOutputBefore
  have hNodeWords : ∀ i<n,readComplex s.memory nodes i=points i := by
    intro i hi
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix initial.memory s.memory nodes i output hPrefix
      (by omega)).trans (hPoints i hi)
  have hValueWords : ∀ i<n,readComplex s.memory (values+row*(2*n)) i=
      rowValues initial.memory values n row i := by
    intro i hi
    have h:=NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix initial.memory s.memory (values+row*(2*n)) i output hPrefix
      (by omega)
    exact h.trans (NLAFFTClientBatchedRowReverseCopy.read_row_address initial.memory values n row i)
  obtain ⟨tc,copied,ec,pc,cc,cacheC,polyC,mc,ic,rc⟩:=row_execute K rows n nodes values output arena row hK hr points
    (rowValues initial.memory values n row) hDistinct s hp hInv.cached hNodeBefore hValuesBefore hOutputBefore hNodeWords hValueWords
  have hCompleted : ∀ j<row+1,rowPolynomial copied.memory output n j=rowInterpolant n values j points initial.memory := by
    intro j hj
    by_cases hPrev : j<row
    · have hKeep : rowPolynomial copied.memory output n j=rowPolynomial s.memory output n j := by
        apply NLAFFTClientPolynomialArrayViewFrame.row_prefix s.memory copied.memory output row n j (output+row*(2*n))
        · intro z hz
          exact mc z (Or.inl hz) (Or.inl (by omega))
        · have h : 2*(row*n)=row*(2*n):=by ring
          omega
        · exact hPrev
      exact hKeep.trans (hInv.completed j hPrev)
    · have heq : j=row:=by omega
      subst j
      exact (row_polynomial_shift copied.memory output n row).trans polyC
  obtain ⟨t,et,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩:=
    advance_execute K rows n nodes values output arena row copied pc cacheC
  have eAll : execute (batchProgram K) (tc+3) s=some t := by
    rw [execute_add,ec,Option.bind_some]
    exact et
  refine ⟨tc+3,t,eAll,by omega,hAt,hCounter,hRows,hOne,hCached,?_,?_,?_,?_⟩
  · change ∀ j<row+1,rowPolynomial t.memory output n j=rowInterpolant n values j points initial.memory
    rw [hMemory]
    exact hCompleted
  · intro z hz hs
    change t.memory z=initial.memory z
    rw [hMemory]
    have hNext : output+(row+1)*(2*n)=output+row*(2*n)+2*n:=by ring
    have hOutside : z<output+row*(2*n) ∨ output+row*(2*n)+2*n ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hOld : z<output ∨ output+row*(2*n) ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr (by omega)
    exact (mc z hOutside hs).trans (hInv.memoryFrame z hOld hs)
  · intro i hi
    change (Function.update t.indices 34506 (t.indices 34506+t.indices 34598)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠34506)]
    exact (hIndex i hi).trans ((ic i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((rc i hi).trans (hInv.realFrame i hi))

end NLAFFTClientBatchedNodeInterpolationBody
