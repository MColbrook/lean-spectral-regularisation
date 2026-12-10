module

public import SpectralRegularisation.Implementation.RootBatchQRCodeAmplitudeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient
theorem qr_amp_intermediate {a : MachineState} {N w b ptr : ℕ} (n1 : 1≤N) (budget : (2*N)^4≤2^b)
    (small : ‖qrWords a ptr w‖≤256) :
    ∀ k,k<w → ‖complexWord a.memory (ptr+2*k)‖≤16*(N:ℝ)*groupScale (8*b):=by
  intro k hk
  have coord : ‖(qrWords a ptr w) ⟨k,hk⟩‖≤‖qrWords a ptr w‖:=PiLp.norm_apply_le (qrWords a ptr w) ⟨k,hk⟩
  have nr : (1:ℝ)≤N:=by exact_mod_cast n1
  have lo : 16≤2^b:=le_trans (by calc (16:ℕ)=2^4:=by decide
                                        _≤(2*N)^4:=by gcongr <;> omega) budget
  have mag : 16≤groupScale (8*b):=by
    unfold groupScale;exact_mod_cast lo.trans (Nat.pow_le_pow_right (by decide) (show b≤8*b by omega))
  refine (coord.trans small).trans ?_
  calc (256:ℝ) = 16*1*16 := by norm_num
       _ ≤ 16*(N:ℝ)*groupScale (8*b) :=by gcongr
theorem qr_product_growth {k l : ℕ} (A : EuclideanSpace ℂ (Fin k)→L[ℂ] EuclideanSpace ℂ (Fin l))
    (x : EuclideanSpace ℂ (Fin k)) (actual : EuclideanSpace ℂ (Fin l)) (normA : ‖A‖≤2)
    (b : ℕ) (err : ‖actual-A x‖≤(groupScale b)⁻¹^20) : ‖actual‖≤2*‖x‖+1:=by
  have mag : 1≤groupScale b:=by unfold groupScale;exact_mod_cast (Nat.one_le_two_pow (n:=b))
  have sm : (groupScale b)⁻¹^20≤1:=pow_le_one₀ (by positivity [mag]) (inv_le_one_of_one_le₀ mag)
  have tr:=norm_sub_le actual (A x)
  calc
    ‖actual‖ = ‖(actual-A x)+A x‖:=by rw [sub_add_cancel]
    _ ≤ ‖actual-A x‖+‖A x‖:=norm_add_le _ _
    _ ≤ 1+2*‖x‖:=add_le_add (err.trans sm) ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right normA (norm_nonneg _)))
    _ = _:=by ring
end NLARootBatch.Packed
end
