module

public import SpectralRegularisation.Implementation.RootBatchMomentNearIsometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

/-- This sharpens qr_norm_comparison in RootBatchMomentNearIsometryWork by keeping its norm-square estimate to six decimal places. A small Gram defect compares norms in the QR coordinates with norms
in the original coordinates, even when the coordinate vector cancels. -/
theorem qr_norm_comparison_ten_ppm {n : ℕ} (n1 : 1≤n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (gram : ‖Qᴴ*Q-1‖≤1/1000000) (u : EuclideanSpace ℂ (Fin n)) :
    |‖Matrix.toEuclideanCLM (𝕜:=ℂ) Q u‖-‖u‖|≤‖u‖/100000 := by
  let T := Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ)
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have one : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖≤1 := by simp
  have product : ‖Qᴴ*Q‖≤1/1000000+1 := by
    have triangle := norm_add_le (Qᴴ*Q-1) (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [sub_add_cancel] at triangle
    linarith
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at product
  have bound : ‖Q‖≤1000001/1000000 := by nlinarith [norm_nonneg Q]
  have adjoint : ‖Qᴴ‖≤1000001/1000000 := by rw [Matrix.l2_opNorm_conjTranspose]; exact bound
  have error : ‖(T (Qᴴ*Q-1)) u‖≤(1/1000000:ℝ)*‖u‖ := by
    apply ((T (Qᴴ*Q-1)).le_opNorm u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Matrix.l2_opNorm_toEuclideanCLM _).le.trans gram
  have back : ‖T Qᴴ (T Q u)‖≤(1000001/1000000:ℝ)*‖T Q u‖ := by
    apply ((T Qᴴ).le_opNorm (T Q u)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Matrix.l2_opNorm_toEuclideanCLM _).le.trans adjoint
  have upper : ‖T Q u‖≤(1000001/1000000:ℝ)*‖u‖ := by
    apply ((T Q).le_opNorm u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Matrix.l2_opNorm_toEuclideanCLM _).le.trans bound
  have difference : (T (Qᴴ*Q-1)) u=T Qᴴ (T Q u)-u := by simp [T,map_sub,map_mul]
  rw [difference] at error
  have triangle := norm_sub_le (T Qᴴ (T Q u)) (T Qᴴ (T Q u)-u)
  rw [sub_sub_cancel] at triangle
  change |‖T Q u‖-‖u‖|≤‖u‖/100000
  rw [abs_le]
  constructor <;> linarith [norm_nonneg u,norm_nonneg (T Q u)]

end NLARootBatch.MomentConstruction
end
