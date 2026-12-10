module

public import SpectralRegularisation.Implementation.RootSeedOrderedShiftWork

@[expose] public section

/-! Operator-norm budget for the actual real diagonal shifts in the seed.
The diagonal operator norm is Mathlib's Euclidean operator norm, not a
dimension-dependent entrywise estimate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDiagonalShift
open DeterministicSpectralRegularisation NLARootSeedOrderedShift
open scoped Matrix.Norms.L2Operator

def shiftDiagonal (n : ℕ) (step : ℝ) : CMatrix n :=
  Matrix.diagonal (fun i : Fin n=>Complex.ofReal ((i.val:ℝ)*step))

def shiftedTriangular {n : ℕ} (T : CMatrix n) (step : ℝ) : CMatrix n :=
  T+shiftDiagonal n step

theorem shiftDiagonal_norm_le (n : ℕ) (step : ℝ) (hs : 0 ≤ step) :
    ‖shiftDiagonal n step‖ ≤ (n:ℝ)*step := by
  rw [shiftDiagonal,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)).mpr
  intro i
  simp only [Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt i.isLt)) hs

theorem shiftDiagonal_delta_bound (n : ℕ) (hn : 0 < n) (delta : ℝ) (hd : 0 ≤ delta) :
    ‖shiftDiagonal n (delta/(8*(n:ℝ)))‖ ≤ delta/8 := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have h:=shiftDiagonal_norm_le n (delta/(8*(n:ℝ))) (by positivity)
  have he : (n:ℝ)*(delta/(8*(n:ℝ)))=delta/8 := by
    field_simp
  rw [he] at h
  exact h

theorem conjugated_shift_norm_le {n : ℕ} (L R : CMatrix n) (K step : ℝ)
    (hs : 0 ≤ step) (hK : ‖L‖*‖R‖ ≤ K) :
    ‖L*shiftDiagonal n step*R‖ ≤ K*((n:ℝ)*step) := by
  have hK0 : 0 ≤ K := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hK
  calc
    _ ≤ (‖L‖*‖shiftDiagonal n step‖)*‖R‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖L‖*‖R‖)*‖shiftDiagonal n step‖ := by ring
    _ ≤ K*((n:ℝ)*step) := mul_le_mul hK (shiftDiagonal_norm_le n step hs)
      (norm_nonneg _) hK0

theorem shiftedTriangular_diagonal {n : ℕ} (T : CMatrix n) (step : ℝ) (i : Fin n) :
    shiftedTriangular T step i i=shiftedNodes (fun j=>T j j) step i := by
  simp [shiftedTriangular,shiftDiagonal,shiftedNodes]

theorem shiftedTriangular_upper {n : ℕ} (T : CMatrix n) (step : ℝ)
    (hT : T.IsUpperTriangular) : (shiftedTriangular T step).IsUpperTriangular := by
  intro i j hij
  have hne : i≠j := ne_of_gt hij
  simp [shiftedTriangular,shiftDiagonal,Matrix.add_apply,hT hij,
    Matrix.diagonal_apply,hne]

theorem shiftedTriangular_charpoly {n : ℕ} (T : CMatrix n) (step : ℝ)
    (hT : T.IsUpperTriangular) :
    (shiftedTriangular T step).charpoly=
      ∏i : Fin n, (Polynomial.X-Polynomial.C (shiftedNodes (fun j=>T j j) step i)) := by
  rw [Matrix.charpoly,Matrix.det_of_isUpperTriangular
    ((shiftedTriangular_upper T step hT).charmatrix)]
  apply Finset.prod_congr rfl
  intro i hi
  simp [Matrix.charmatrix_apply,shiftedTriangular_diagonal]

end NLARootSeedDiagonalShift
end
