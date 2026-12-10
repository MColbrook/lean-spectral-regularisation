module

public import SpectralRegularisation.Implementation.RootSeedKrylovBoundsWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicSolveWork

@[expose] public section

/-! The unit upper-triangular coefficient transform in the seed.
This defines the candidate descending-power coefficient matrix. Its equality
with the adjugate-column polynomial is a separate identity, not an assumption
or a consequence of the name. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrix
open DeterministicSpectralRegularisation Matrix
open NLARootSeedKrylov NLARootSeedKrylovQuantitative NLARootSeedKrylovBounds
open NLARootSeedCharacteristicSolve NLARootSeedClipping NLAResolventCofactorCaps
open scoped Matrix.Norms.L2Operator

def coefficientUpper {n : ℕ} (H : CMatrix n) : CMatrix n :=
  fun row col => if row.val ≤ col.val then H.charpoly.coeff (n+row.val-col.val) else 0

def candidateCoefficientMatrix {n : ℕ} (H : CMatrix n) : CMatrix n :=
  krylovMatrix H*coefficientUpper H

theorem coefficientUpper_diagonal {n : ℕ} (H : CMatrix n) (i : Fin n) :
    coefficientUpper H i i=1 := by
  simp [coefficientUpper,charpoly_top_coefficient]

theorem coefficientUpper_isUpperTriangular {n : ℕ} (H : CMatrix n) :
    (coefficientUpper H).IsUpperTriangular := by
  intro i j hij
  have hh : ¬i.val ≤ j.val := not_le_of_gt (show j.val < i.val from hij)
  simp [coefficientUpper,hh]

theorem coefficientUpper_det {n : ℕ} (H : CMatrix n) :
    (coefficientUpper H).det=1 := by
  rw [Matrix.det_of_isUpperTriangular (coefficientUpper_isUpperTriangular H)]
  simp [coefficientUpper_diagonal]

theorem candidateCoefficientMatrix_det {n : ℕ} (H : CMatrix n) :
    (candidateCoefficientMatrix H).det=(krylovMatrix H).det := by
  rw [candidateCoefficientMatrix,Matrix.det_mul,coefficientUpper_det,mul_one]

theorem candidateCoefficientMatrix_isUnit {n : ℕ} (H : CMatrix n)
    (hUnit : IsUnit (krylovMatrix H)) : IsUnit (candidateCoefficientMatrix H) := by
  rw [Matrix.isUnit_iff_isUnit_det,candidateCoefficientMatrix_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hUnit

theorem clipped_candidate_det_norm_lower {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (eta : ℝ) (heta : 0 ≤ eta) :
    eta^(n*(n-1)/2) ≤ ‖(candidateCoefficientMatrix (clippedH H eta)).det‖ := by
  rw [candidateCoefficientMatrix_det]
  exact clipped_krylov_det_norm_lower H hH eta heta

theorem coefficientUpper_norm_le {n : ℕ} (H : CMatrix n) (M : ℝ) (hM : 0 ≤ M)
    (hCoeff : ∀k : ℕ, k ≤ n → ‖H.charpoly.coeff k‖ ≤ M) :
    ‖coefficientUpper H‖ ≤ (n:ℝ)*M := by
  apply operatorNorm_le_card_mul_entry_bound _ M hM
  intro row col
  by_cases hc : row.val ≤ col.val
  · simp only [coefficientUpper,if_pos hc]
    exact hCoeff _ (by omega)
  · simpa only [coefficientUpper,if_neg hc,norm_zero] using hM

theorem candidateCoefficientMatrix_norm_le {n : ℕ} (H : CMatrix n)
    (hH : ‖H‖ ≤ 2) (M : ℝ) (hM : 0 ≤ M)
    (hCoeff : ∀k : ℕ, k ≤ n → ‖H.charpoly.coeff k‖ ≤ M) :
    ‖candidateCoefficientMatrix H‖ ≤ (n:ℝ)^2*(2:ℝ)^n*M := by
  have hv := krylovMatrix_norm_le H hH
  have ht := coefficientUpper_norm_le H M hM hCoeff
  change ‖krylovMatrix H*coefficientUpper H‖ ≤ _
  calc
    _  ≤  ‖krylovMatrix H‖*‖coefficientUpper H‖ := norm_mul_le _ _
    _  ≤  ((n:ℝ)*(2:ℝ)^n)*((n:ℝ)*M) :=
      mul_le_mul hv ht (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NLARootSeedCoefficientMatrix
end
