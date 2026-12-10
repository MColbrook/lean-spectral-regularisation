module

/- Attributed source port of BatchedPolynomialWindowRowModelWork; original pinned source SHA256 7705603b01fb522aa20e634a658afa0f647b2b6f5c4c07e54b84aa508cf98dcc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWindowMatrixViewWork

@[expose] public section

/-! Ghost row-polynomial views derived from ordinary gathered words. No new
runtime input or prepared polynomial object is introduced. -/
noncomputable section
namespace NLAFFTClientBatchedPolynomialWindowRowModel
open NLABatchedPolynomialWindowData NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView

def windowPolynomial (V : Layout) (initial : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  Polynomial.ofFn V.outCount (fun k => expectedCoefficient V initial row col k.val)

theorem window_degree (V : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (windowPolynomial V initial row col).degree<(V.outCount:WithBot ℕ) :=
  Polynomial.ofFn_degree_lt _

theorem window_coefficient (V : Layout) (initial : ℕ → ℝ) (row col k : ℕ) :
    (windowPolynomial V initial row col).coeff k=
      if k<V.outCount then expectedCoefficient V initial row col k else 0 := by
  by_cases hk : k<V.outCount
  · rw [if_pos hk]
    exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
  · rw [if_neg hk]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (window_degree V initial row col).trans_le (by exact_mod_cast Nat.le_of_not_gt hk)

theorem expected_coefficient_zero (V : Layout) (initial : ℕ → ℝ) (row col k : ℕ)
    (hShift : V.shift=0) (hk : V.sourceCount ≤ k) : expectedCoefficient V initial row col k=0 := by
  unfold expectedCoefficient
  apply if_neg
  intro h
  have ha : available V row ≤ V.sourceCount := Nat.min_le_left _ _
  rw [hShift] at h
  omega

theorem padded_window_eq (V : Layout) (initial : ℕ → ℝ) (row col : ℕ)
    (hShift : V.shift=0) (hCount : V.sourceCount ≤ V.outCount) :
    windowPolynomial V initial row col=
      windowPolynomial {V with outCount:=V.sourceCount} initial row col := by
  apply Polynomial.ext
  intro k
  rw [window_coefficient,window_coefficient]
  change (if k<V.outCount then expectedCoefficient V initial row col k else 0)=
    (if k<V.sourceCount then expectedCoefficient V initial row col k else 0)
  by_cases hk : k<V.sourceCount
  · rw [if_pos (lt_of_lt_of_le hk hCount),if_pos hk]
  · rw [expected_coefficient_zero V initial row col k hShift (Nat.le_of_not_gt hk)]
    simp

theorem padded_window_degree (V : Layout) (initial : ℕ → ℝ) (row col : ℕ)
    (hShift : V.shift=0) (hCount : V.sourceCount ≤ V.outCount) :
    (windowPolynomial V initial row col).degree<(V.sourceCount:WithBot ℕ) := by
  rw [padded_window_eq V initial row col hShift hCount]
  exact window_degree {V with outCount:=V.sourceCount} initial row col

theorem gathered_row (V : Layout) (initial memory : ℕ → ℝ) (row col : ℕ)
    (hCompleted : Completed V memory initial (V.outRows*V.outCols))
    (hr : row<V.outRows) (hc : col<V.outCols) :
    rowPolynomial memory V.output V.outCount (row*V.outCols+col)=windowPolynomial V initial row col := by
  have hPos : 0<V.outCols := by omega
  have hm:=Nat.mul_le_mul_right V.outCols (show row+1 ≤ V.outRows by omega)
  have hEntry : row*V.outCols+col<V.outRows*V.outCols := by nlinarith only [hm,hc]
  have hDiv : (row*V.outCols+col)/V.outCols=row := by
    rw [show row*V.outCols+col=V.outCols*row+col by ring,Nat.mul_add_div hPos,Nat.div_eq_of_lt hc,Nat.add_zero]
  have hMod : (row*V.outCols+col)%V.outCols=col := by
    rw [show row*V.outCols+col=V.outCols*row+col by ring,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  apply Polynomial.ext
  intro k
  by_cases hk : k<V.outCount
  · rw [row_coefficient memory V.output V.outCount (row*V.outCols+col) k hk,
      window_coefficient,if_pos hk]
    have hWords:=completed_coefficient V memory initial (V.outRows*V.outCols) (row*V.outCols+col) k hCompleted hEntry hk
    rw [hDiv,hMod] at hWords
    convert hWords using 1
    apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex,outputCursor] <;> congr 1 <;> ring
  · rw [window_coefficient,if_neg hk]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (row_degree memory V.output V.outCount (row*V.outCols+col)).trans_le
      (by exact_mod_cast Nat.le_of_not_gt hk)

end NLAFFTClientBatchedPolynomialWindowRowModel
