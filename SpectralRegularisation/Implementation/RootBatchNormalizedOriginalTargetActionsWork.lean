module

public import SpectralRegularisation.Implementation.RootBatchOriginalSourceIdealsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalAfterTransformWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open Matrix NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLAResolventTrueVectors NLAResolventVectorAccuracy
theorem normalized_original_right {n r s:ℕ} (D:SourceData n r s) (z:ℂ) (label:Fin r) (i:Fin n) (P:ℝ):
    (∑ k:Fin r,D.Q i k*((rightSmall D.eigenvals z D.Q D.F D.S).adjugate k label/(P:ℂ)))/(z-D.eigenvals i)=
      ((P⁻¹:ℝ):ℂ)*originalRightCofactorCoordinates D z label i 0:=by
  rw [originalRightCofactorCoordinates,Matrix.mul_assoc]
  simp only [NLAResolventVectorAlgebra.resolvent,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,adjugateColumn]
  simp_rw [div_eq_mul_inv,←mul_assoc]
  rw [←Finset.sum_mul];push_cast;ring
theorem normalized_original_left {n r s:ℕ} (D:SourceData n r s) (z:ℂ) (label:Fin s) (i:Fin n) (P:ℝ) (d:Fin n→ℝ):
    (∑ k:Fin s,((d i:ℂ)⁻¹*D.S i k)*(star ((leftSmall D.eigenvals z D.Q D.F D.S).adjugate label k)/(P:ℂ)))/(star z-star (D.eigenvals i))=
      ((P⁻¹:ℝ):ℂ)*originalLeftCofactorCoordinates D z label d i 0:=by
  rw [originalLeftCofactorCoordinates,Matrix.mul_assoc]
  simp only [NLAResolventVectorAlgebra.resolvent,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,adjugateRow,Matrix.conjTranspose_apply]
  have ds (k:Fin s) : (∑ t:Fin n,Matrix.diagonal (fun a=>(d a:ℂ)⁻¹) i t*D.S t k)=(d i:ℂ)⁻¹*D.S i k:=by rw [←Matrix.mul_apply,Matrix.diagonal_mul]
  simp_rw [ds,div_eq_mul_inv,←mul_assoc]
  rw [←Finset.sum_mul];push_cast;ring
end NLARootBatch.Packed
end
