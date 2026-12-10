module

public import SpectralRegularisation.Implementation.RootBatchQRProductMatrixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace NLARootBatch.Packed
open Matrix
open scoped Matrix.Norms.L2Operator
theorem qr_matrix_growth {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℂ) (normA : ‖A‖≤2)
    (b : ℕ) (x : EuclideanSpace ℂ (Fin k)) (actual : EuclideanSpace ℂ (Fin n))
    (err : ‖actual-qrMatVec A x‖≤(groupScale b)⁻¹^20) : ‖actual‖≤2*‖x‖+1:=by
  have mag : 1≤groupScale b:=by unfold groupScale;exact_mod_cast (Nat.one_le_two_pow (n:=b))
  have sm : (groupScale b)⁻¹^20≤1:=pow_le_one₀ (by positivity [mag]) (inv_le_one_of_one_le₀ mag)
  have cap : ‖qrMatVec A x‖≤‖A‖*‖x‖:=Matrix.l2_opNorm_mulVec A x
  calc
    ‖actual‖=‖(actual-qrMatVec A x)+qrMatVec A x‖:=by rw [sub_add_cancel]
    _ ≤ ‖actual-qrMatVec A x‖+‖qrMatVec A x‖:=norm_add_le _ _
    _ ≤ 1+2*‖x‖:=add_le_add (err.trans sm) (cap.trans (mul_le_mul_of_nonneg_right normA (norm_nonneg _)))
    _ = _:=by ring
end NLARootBatch.Packed
end
