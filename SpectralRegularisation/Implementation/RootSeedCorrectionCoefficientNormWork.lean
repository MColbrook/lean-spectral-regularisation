module

public import SpectralRegularisation.Implementation.RootSeedCorrectionNormWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientInverseWork

@[expose] public section

/-! Source-faithful l1 coefficient control of the explicit seed perturbation.
Reuses NLARootResidualCover.coefficientNorm from the checked root package. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCorrectionCoefficientNorm
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedRowInterpolation NLARootSeedPoleAssignment NLARootSeedCorrectionNorm
open NLARootSeedClipping NLARootSeedKrylov NLARootSeedCoefficientInverse
open NLARootResidualCover
open scoped Matrix.Norms.L2Operator

theorem coefficient_prefix_sum_le (p : ℂ[X]) (n : ℕ) :
    (∑i : Fin n,‖p.coeff i.val‖)≤coefficientNorm p := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖p.coeff i‖) n]
  calc
    _ ≤ ∑i ∈ Finset.range n ∪ p.support,‖p.coeff i‖ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro i hi hnot
      exact norm_nonneg _
    _ = coefficientNorm p := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i hi hnot
      have hz : p.coeff i=0 := by
        by_contra hn
        exact hnot (Polynomial.mem_support_iff.mpr hn)
      simp only [hz,norm_zero]

theorem descending_difference_sum_le {n : ℕ} (H : CMatrix n) (f : ℂ[X]) :
    (∑i,‖descendingDifference H f i‖)≤coefficientNorm (H.charpoly-f) := by
  classical
  have he : (∑i : Fin n,‖descendingDifference H f i‖)=
      ∑i : Fin n,‖(H.charpoly-f).coeff i.val‖ := by
    simp only [descendingDifference,← Polynomial.coeff_sub]
    apply Finset.sum_bij (fun i hi => (⟨n-1-i.val,by omega⟩ : Fin n))
    · intro i hi
      exact Finset.mem_univ _
    · intro i hi j hj hij
      have hv:=congrArg Fin.val hij
      dsimp at hv
      apply Fin.ext
      omega
    · intro j hj
      refine ⟨⟨n-1-j.val,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      dsimp
      omega
    · intro i hi
      rfl
  rw [he]
  exact coefficient_prefix_sum_le _ _

theorem assigned_correction_l1_bound {n : ℕ} (H : CMatrix n) (hpos : 0<n) (f : ℂ[X]) :
    ‖assignedRowMatrix H hpos (correctionRow H f)-H‖≤
      ‖(NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹‖*coefficientNorm (H.charpoly-f) := by
  apply (assigned_correction_error_bound H hpos f).trans
  exact mul_le_mul_of_nonneg_left (descending_difference_sum_le H f) (norm_nonneg _)

theorem clipped_correction_l1_bound {n : ℕ} (H : CMatrix n) (hpos : 0<n)
    (hH : upperHessenberg H) (hNorm : ‖H‖≤100/99) (eta : ℝ)
    (heta : 0<eta) (hSmall : eta≤1/128) (f : ℂ[X]) :
    ‖assignedRowMatrix (clippedH H eta) hpos (correctionRow (clippedH H eta) f)-clippedH H eta‖≤
      (coefficientScale n)^(4*n)/eta^(n*(n-1)/2)*coefficientNorm ((clippedH H eta).charpoly-f) := by
  apply (assigned_correction_l1_bound _ hpos f).trans
  exact mul_le_mul_of_nonneg_right
    (clipped_candidate_inverse_norm_le H hH hNorm eta heta hSmall) (coefficientNorm_nonneg _)

end NLARootSeedCorrectionCoefficientNorm
end
