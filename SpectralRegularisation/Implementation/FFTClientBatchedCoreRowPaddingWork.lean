module

/- Attributed source port of BatchedCoreRowPaddingWork; original pinned source SHA256 4274cc02b61663c462e877490a4f8fcb96a56269fe33219898fc792833b12a88. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowCoefficientWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapCoefficientWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialCoefficientArrayViewWork

@[expose] public section

/-! A checked use of the existing physical zero-filling window kernel for
ordinary polynomial rows. No preinitialized padding or polynomial input is
supplied. The dyadic-order selector and the whole outer wrapper are separate. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRowPadding
open Polynomial DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowData NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreHalfSwapCoefficient

def panel (rows n N shift source output : ℕ) : Layout :=
  {outRows:=rows,sourceRows:=rows,sourceCols:=1,sourceCount:=n,outCount:=N,
    rowStart:=0,colStart:=0,rowStride:=n,colStride:=0,rowCap:=rows*n,
    outCols:=1,shift:=shift,source:=source,output:=output}

theorem available_eq (rows n N shift source output row : ℕ) (hr : row<rows) :
    available (panel rows n N shift source output) row=n := by
  have h:=Nat.mul_le_mul_right n (show row+1 ≤ rows by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  simp only [available,panel,Nat.zero_add]
  exact Nat.min_eq_left (by omega)

theorem expected_coefficient (rows n N shift source output row k : ℕ)
    (hr : row<rows) (initial : ℕ → ℝ) :
    expectedCoefficient (panel rows n N shift source output) initial row 0 k=
      (X^shift*rowPolynomial initial source n row).coeff k := by
  rw [coeff_X_pow_mul']
  have ha:=available_eq rows n N shift source output row hr
  unfold expectedCoefficient
  rw [ha]
  by_cases hs : shift ≤ k
  · rw [if_pos hs]
    by_cases hk : k-shift<n
    · rw [if_pos (show (panel rows n N shift source output).rowStart+row <
          (panel rows n N shift source output).sourceRows ∧
          (panel rows n N shift source output).colStart+0 <
          (panel rows n N shift source output).sourceCols ∧
          (panel rows n N shift source output).shift ≤ k ∧
          k < (panel rows n N shift source output).shift+n by
            dsimp only [panel];exact ⟨by omega,by decide,hs,by omega⟩)]
      rw [row_coefficient initial source n row (k-shift) hk]
      simp only [NLAPolynomialDegree.readComplex,sourceCursor,rowBase,panel,
        Nat.zero_add,Nat.zero_mul,Nat.add_zero]
      congr 1 <;> ring
    · rw [if_neg (by dsimp only [panel];omega)]
      have hz : (rowPolynomial initial source n row).coeff (k-shift)=0 :=
        (Polynomial.degree_lt_iff_coeff_zero _ _).mp (row_degree initial source n row) (k-shift) (by omega)
      exact hz.symm
  · rw [if_neg hs,if_neg (by dsimp only [panel];omega)]

theorem completed_rows (rows n N shift source output : ℕ) (initial memory : ℕ → ℝ)
    (hc : Completed (panel rows n N shift source output) memory initial rows) :
    Rows memory output rows N (fun row => X^shift*rowPolynomial initial source n row) := by
  intro row hr k hk
  have he:=completed_coefficient (panel rows n N shift source output) memory initial rows row k hc hr hk
  simp only [panel,Nat.div_one,Nat.mod_one] at he
  have heAddr : output+2*(row*N+k)=outputCursor (panel rows n N shift source output) row+2*k := by
    dsimp only [outputCursor,panel]
    ring
  have hp:=expected_coefficient rows n N shift source output row k hr initial
  rw [←hp]
  unfold NLAPolynomialDegree.readComplex
  rw [heAddr]
  simpa only [panel,outputCursor,Nat.add_assoc] using he

theorem rowPaddingProgram_correct (rows n N shift source output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hi : Inputs (panel rows n N shift source output) s)
    (hBefore : source+2*(rows*n+n) ≤ output) (hShift : shift+n ≤ N) :
    ∃ ticks t,execute NLABatchedPolynomialWindowProgram.panelProgram ticks s=some t ∧
      Halted NLABatchedPolynomialWindowProgram.panelProgram t ∧
      ticks ≤ rows*(8*N+12*n+41)+42 ∧
      Rows t.memory output rows N (fun row => X^shift*rowPolynomial s.memory source n row) ∧
      (∀ z,z<output ∨ output+2*N*rows ≤ z → t.memory z=s.memory z) ∧
      (∀ i,12800 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,pc,ct,ht,h0,h1,h2,h15,h16,mt,it,rt⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct (panel rows n N shift source output) s hp hi
      (by simpa only [panel,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using hBefore) hShift
  refine ⟨ticks,t,he,hh,?_,completed_rows rows n N shift source output s.memory t.memory
    (by simpa only [panel,Nat.mul_one] using ht),?_,it,rt⟩
  · simpa only [panel,Nat.mul_one] using ct
  · simpa only [panel,Nat.mul_one] using mt

end NLAFFTClientBatchedCoreRowPadding
