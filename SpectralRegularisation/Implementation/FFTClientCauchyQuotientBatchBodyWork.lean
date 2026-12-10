module

/- Attributed source port of CauchyQuotientBatchBodyWork; original pinned source SHA256 8517960fdae850ce866779a6029a1d3a18cbaf3f0fd1587f4753b147d4a7eb1a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchRowWork
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseCopyWork

@[expose] public section
noncomputable section
namespace NLAFFTClientCauchyQuotientBatchBody
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLACauchyQuotientBatchProgram NLAFFTClientCauchyQuotientBatchInvariant NLAFFTClientCauchyQuotientBatchControl NLAFFTClientCauchyQuotientBatchRow

theorem body_execute (rows n denominator source output arena row : ℕ) (initial s : MachineState)
    (hr : row<rows) (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hDen : ∀ i<n,readComplex initial.memory denominator i≠0)
    (hp : s.pc=address 2) (hInv : Invariant rows n denominator source output arena initial row s) :
    ∃ ticks t,execute batchProgram ticks s=some t ∧ ticks ≤ 31*n+18 ∧
      batchProgram[t.pc]?=some (.indexAdd 36006 36006 36098 (address 1)) ∧
      t.indices 36006=row ∧ t.indices 36000=rows ∧ t.indices 36098=1 ∧
      Invariant rows n denominator source output arena initial (row+1)
        (countedLoopBump t 36006 36098 (address 1)) := by
  have hPrefix:=input_prefix rows n denominator source output arena row initial s hInv
  have hEnd:=source_row_before_output rows n source output row hr hSourceBefore
  have hX : ∀ i<n,readComplex s.memory (source+row*(2*n)) i=rowValues initial.memory source n row i := by
    intro i hi
    exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix initial.memory s.memory (source+row*(2*n)) i output hPrefix
      (by omega)).trans (NLAFFTClientBatchedRowReverseCopy.read_row_address initial.memory source n row i)
  have hY : ∀ i<n,readComplex s.memory denominator i=readComplex initial.memory denominator i := by
    intro i hi
    exact NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix initial.memory s.memory denominator i output hPrefix (by omega)
  obtain ⟨tc,copied,ec,pc,cc,cacheC,valuesC,mc,ic,rc⟩:=row_execute rows n denominator source output arena row hr
    (rowValues initial.memory source n row) (readComplex initial.memory denominator) hDen s hp hInv.cached
      hSourceBefore hDenBefore hX hY
  have hCompleted : ∀ j<row+1,∀ i<n,readComplex copied.memory output (j*n+i)=rowQuotient initial.memory source denominator n j i := by
    intro j hj i hi
    by_cases hPrev : j<row
    · have hKeep : readComplex copied.memory output (j*n+i)=readComplex s.memory output (j*n+i) := by
        apply NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix s.memory copied.memory output (j*n+i) (output+row*(2*n))
        · intro z hz
          exact mc z (Or.inl hz)
        · have h:=Nat.mul_le_mul_right n (show j+1 ≤ row by omega)
          nlinarith only [hi,h]
      exact hKeep.trans (hInv.completed j hPrev i hi)
    · have heq : j=row:=by omega
      subst j
      exact (NLAFFTClientBatchedRowReverseCopy.read_row_address copied.memory output n row i).symm.trans (valuesC i hi)
  obtain ⟨t,et,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩:=
    advance_execute rows n denominator source output arena row copied pc cacheC
  have eAll : execute batchProgram (tc+3) s=some t := by
    rw [execute_add,ec,Option.bind_some]
    exact et
  refine ⟨tc+3,t,eAll,by omega,hAt,hCounter,hRows,hOne,hCached,?_,?_,?_,?_⟩
  · change ∀ j<row+1,∀ i<n,readComplex t.memory output (j*n+i)=rowQuotient initial.memory source denominator n j i
    rw [hMemory]
    exact hCompleted
  · intro z hz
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
    exact (mc z hOutside).trans (hInv.memoryFrame z hOld)
  · intro i hi
    change (Function.update t.indices 36006 (t.indices 36006+t.indices 36098)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠36006)]
    exact (hIndex i hi).trans ((ic i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((rc i hi).trans (hInv.realFrame i hi))
end NLAFFTClientCauchyQuotientBatchBody
