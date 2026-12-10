module

public import SpectralRegularisation.Implementation.RootSeedPoleAssignmentWork

@[expose] public section

/-! Exact Euclidean bounds for the explicit cyclic correction row.
The bilinear outer-product norm is reused from the checked development and
all matrix norms are the Euclidean operator norm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCorrectionNorm
open DeterministicSpectralRegularisation Polynomial Matrix
open NLARootSeedKrylov NLARootSeedRowInterpolation NLARootSeedPoleAssignment
open scoped Matrix.Norms.L2Operator

def vectorView {n : ℕ} (v : Fin n → ℂ) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v

theorem firstCoordinate_norm (n : ℕ) (hpos : 0<n) :
    ‖vectorView (firstCoordinate n)‖=1 := by
  classical
  have he : firstCoordinate n=Pi.single (⟨0,hpos⟩ : Fin n) (1:ℂ) := by
    funext i
    simp [firstCoordinate,Pi.single_apply,Fin.ext_iff]
  rw [he]
  change ‖(PiLp.single 2 (⟨0,hpos⟩ : Fin n) (1:ℂ) : EuclideanSpace ℂ (Fin n))‖=1
  simp

theorem firstOuter_norm_eq (n : ℕ) (hpos : 0<n) (v : Fin n → ℂ) :
    ‖Matrix.vecMulVec (firstCoordinate n) v‖=‖vectorView v‖ := by
  have hh:=NLAEuclideanOuterProduct.outerProduct_norm
    (vectorView (firstCoordinate n)) (vectorView v)
  change ‖Matrix.vecMulVec (firstCoordinate n) v‖=
    ‖vectorView (firstCoordinate n)‖*‖vectorView v‖ at hh
  simpa only [firstCoordinate_norm n hpos,one_mul] using hh

theorem vecMul_euclidean_norm_le {n : ℕ} (hpos : 0<n) (M : CMatrix n) (v : Fin n → ℂ) :
    ‖vectorView (v ᵥ* M)‖≤‖M‖*‖vectorView v‖ := by
  have hh:=norm_mul_le (Matrix.vecMulVec (firstCoordinate n) v) M
  rw [Matrix.vecMulVec_mul,firstOuter_norm_eq n hpos,firstOuter_norm_eq n hpos] at hh
  simpa only [mul_comm] using hh

theorem vector_norm_le_sum {n : ℕ} (v : Fin n → ℂ) :
    ‖vectorView v‖≤∑i,‖v i‖ := by
  classical
  have he : vectorView v=∑i,(PiLp.single 2 i (v i) : EuclideanSpace ℂ (Fin n)) := by
    have hf : v=∑i : Fin n,Pi.single i (v i) := by
      funext j
      simp [Pi.single_apply]
    simpa only [vectorView,WithLp.toLp_sum,PiLp.toLp_single] using
      congrArg (WithLp.toLp 2) hf
  calc
    _ = ‖∑i,(PiLp.single 2 i (v i) : EuclideanSpace ℂ (Fin n))‖ := congrArg norm he
    _ ≤ ∑i,‖(PiLp.single 2 i (v i) : EuclideanSpace ℂ (Fin n))‖ := norm_sum_le _ _
    _ = _ := by simp only [PiLp.norm_single]

theorem assignedRowMatrix_sub_eq {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) :
    assignedRowMatrix H hpos ell-H=Matrix.vecMulVec (firstCoordinate n) ell := by
  classical
  ext i j : 1
  by_cases hi : i=(⟨0,hpos⟩ : Fin n)
  · subst i
    simp only [Matrix.sub_apply,assignedRowMatrix,Matrix.updateRow_self,Pi.add_apply,
      Matrix.vecMulVec_apply,firstCoordinate,ite_true,one_mul]
    simp
  · have hv : i.val≠0 := by
      intro h
      exact hi (Fin.ext h)
    simp only [Matrix.sub_apply,assignedRowMatrix,Matrix.updateRow_ne hi,
      Matrix.vecMulVec_apply,firstCoordinate,ite_eq_right hv,zero_mul,sub_self]

theorem assignedRowMatrix_error_norm_eq {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) :
    ‖assignedRowMatrix H hpos ell-H‖=‖vectorView ell‖ := by
  rw [assignedRowMatrix_sub_eq,firstOuter_norm_eq n hpos]

theorem correctionRow_norm_le {n : ℕ} (H : CMatrix n) (hpos : 0<n) (f : ℂ[X]) :
    ‖vectorView (correctionRow H f)‖≤‖(NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹‖*
      (∑i,‖descendingDifference H f i‖) := by
  apply (vecMul_euclidean_norm_le hpos _ _).trans
  exact mul_le_mul_of_nonneg_left (vector_norm_le_sum _) (norm_nonneg _)

theorem assigned_correction_error_bound {n : ℕ} (H : CMatrix n) (hpos : 0<n) (f : ℂ[X]) :
    ‖assignedRowMatrix H hpos (correctionRow H f)-H‖≤
      ‖(NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹‖*(∑i,‖descendingDifference H f i‖) := by
  rw [assignedRowMatrix_error_norm_eq]
  exact correctionRow_norm_le H hpos f

end NLARootSeedCorrectionNorm
end
