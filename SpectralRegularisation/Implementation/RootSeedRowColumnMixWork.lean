module

public import SpectralRegularisation.Implementation.RootSeedHessenbergStepWork

@[expose] public section

/-! Identification of physical two-vector mix formulas with sparse matrix
actions. The column mix uses transpose coefficients, without conjugation.
All complex products here are scalar field products. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowColumnMix
open DeterministicSpectralRegularisation Matrix
open NLARootSeedPairAlgebra NLARootSeedSparsePair NLARootSeedHessenbergStep

def mixRows {n : ℕ} (i j : Fin n) (M : PairMatrix) (H : CMatrix n) : CMatrix n :=
  fun row col =>
    if row=i then M 0 0*H i col+M 0 1*H j col
    else if row=j then M 1 0*H i col+M 1 1*H j col
    else H row col

def mixColumns {n : ℕ} (i j : Fin n) (N : PairMatrix) (H : CMatrix n) : CMatrix n :=
  fun row col =>
    if col=i then N 0 0*H row i+N 1 0*H row j
    else if col=j then N 0 1*H row i+N 1 1*H row j
    else H row col

theorem mixRows_eq_left {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M : PairMatrix) (H : CMatrix n) :
    mixRows i j M H=sparsePair i j M*H := by
  ext row col
  by_cases hri : row=i
  · subst row
    rw [left_action_first i j hij]
    simp [mixRows]
  · by_cases hrj : row=j
    · subst row
      rw [left_action_second i j hij]
      simp [mixRows,hij.symm]
    · rw [left_action_other i j hij M H row col hri hrj]
      simp [mixRows,hri,hrj]

theorem mixColumns_eq_right {n : ℕ} (i j : Fin n) (hij : i≠j)
    (N : PairMatrix) (H : CMatrix n) :
    mixColumns i j N H=H*sparsePair i j N := by
  ext row col
  by_cases hci : col=i
  · subst col
    rw [right_action_first i j hij]
    simp [mixColumns,mul_comm]
  · by_cases hcj : col=j
    · subst col
      rw [right_action_second i j hij]
      simp [mixColumns,hij.symm,mul_comm]
    · rw [right_action_other i j hij N H row col hci hcj]
      simp [mixColumns,hci,hcj]

theorem mix_similarity {n : ℕ} (i j : Fin n) (hij : i≠j)
    (M N : PairMatrix) (H : CMatrix n) :
    mixColumns i j N (mixRows i j M H)=
      (sparsePair i j M*H)*sparsePair i j N := by
  rw [mixColumns_eq_right i j hij,mixRows_eq_left i j hij]

end NLARootSeedRowColumnMix
end
