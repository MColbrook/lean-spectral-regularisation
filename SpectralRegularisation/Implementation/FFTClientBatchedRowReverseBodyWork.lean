module

/- Attributed source port of BatchedRowReverseBodyWork; original pinned source SHA256 f5c1e5599327deeb513568194d8b5fb209cb6bf67e0286bd8c0eefa352e3525f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseCopyWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayViewFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedRowReverseBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialCoefficientArrayView
open NLABatchedRowReverseProgram NLAFFTClientBatchedRowReverseData NLAFFTClientBatchedRowReverseControl NLAFFTClientBatchedRowReverseCopy

theorem source_row_preserved (rows count source output row : ℕ) (initial s : MachineState)
    (hr : row<rows)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source)
    (hFrame : ∀ z,z<output ∨ output+rows*(2*count) ≤ z → s.memory z=initial.memory z) :
    rowPolynomial s.memory source count row=rowPolynomial initial.memory source count row := by
  apply NLAFFTClientPolynomialArrayViewFrame.row_words initial.memory s.memory source count row
  intro i hi
  rw [←read_row_address s.memory source count row i,
    ←read_row_address initial.memory source count row i]
  have hEnd:=row_end_le rows count row hr
  apply Complex.ext <;> dsimp only [readComplex] <;> apply hFrame
  all_goals rcases hSeparate with h|h
  all_goals first | left;omega | right;omega

theorem body_execute (rows count source output row : ℕ) (initial s : MachineState) (hr : row<rows)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source)
    (hpc : s.pc=address 2) (hInv : Invariant rows count source output initial row s) :
    ∃ ticks t,execute rowReverseProgram ticks s=some t ∧ ticks ≤ 11*count+15 ∧
      rowReverseProgram[t.pc]?=some (.indexAdd 28144 28144 28151 (address 1)) ∧
      t.indices 28144=row ∧ t.indices 28140=rows ∧ t.indices 28151=1 ∧
      Invariant rows count source output initial (row+1)
        (countedLoopBump t 28144 28151 (address 1)) := by
  obtain ⟨tc,copied,hec,hpcopy,htc,hcc,hWords,hCopyMem,hCopyIdx,hCopyReal⟩:=
    reverse_execute rows count source output row s hr hSeparate hpc hInv.cached
  have hEnd:=row_end_le rows count row hr
  have hAll : Reversed initial.memory copied.memory source output (row+1) count := by
    intro j hj i hi
    by_cases hPrev : j<row
    · have hBefore:=row_end_le row count j hPrev
      have hKeep : readComplex copied.memory output (j*count+i)=
          readComplex s.memory output (j*count+i) := by
        rw [←read_row_address copied.memory output count j i,
          ←read_row_address s.memory output count j i]
        apply Complex.ext <;> dsimp only [readComplex] <;> apply hCopyMem <;> left <;> omega
      exact hKeep.trans (hInv.reversed j hPrev i hi)
    · have heq : j=row := by omega
      subst j
      have hPoly:=source_row_preserved rows count source output row initial s hr hSeparate hInv.memoryFrame
      have h:=hWords i hi
      rw [read_row_address copied.memory output count row i,hPoly] at h
      exact h
  obtain ⟨t,hea,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩:=
    advance_execute rows count source output row copied hpcopy hcc
  have hExec : execute rowReverseProgram (tc+3) s=some t := by
    rw [execute_add,hec,Option.bind_some]
    exact hea
  refine ⟨tc+3,t,hExec,by omega,hAt,hCounter,hRows,hOne,hCached,?_,?_,?_,?_⟩
  · change Reversed initial.memory t.memory source output (row+1) count
    rw [hMemory]
    exact hAll
  · intro z hz
    change t.memory z=initial.memory z
    rw [hMemory]
    have hOutside : z<output+row*(2*count) ∨ output+row*(2*count)+2*count ≤ z := by
      rcases hz with h|h
      · left;omega
      · right;omega
    exact (hCopyMem z hOutside).trans (hInv.memoryFrame z hz)
  · intro i hi
    change (Function.update t.indices 28144 (t.indices 28144+t.indices 28151)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠28144)]
    exact (hIndex i hi).trans ((hCopyIdx i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((hCopyReal i hi).trans (hInv.realFrame i hi))

end NLAFFTClientBatchedRowReverseBody
