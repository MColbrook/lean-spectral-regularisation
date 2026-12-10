module

public import SpectralRegularisation

@[expose] public section

/-! A positive real squared norm always admits a finite dyadic range witness.
This is existence only. A caller claiming a uniform runtime must prove its
specific p bound from its own computed input estimates. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDyadicNormEstimate

theorem nat_le_four_pow (p : ℕ) : (p:ℝ) ≤ (4:ℝ)^p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hpow : (1:ℝ) ≤ (4:ℝ)^p := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    nlinarith

theorem exists_dyadic_window (x : ℝ) (hx : 0<x) :
    ∃ p : ℕ, x ≤ (4:ℝ)^p ∧ 1 ≤ (4:ℝ)^p*x := by
  obtain ⟨p,hp⟩ := exists_nat_gt (max x x⁻¹)
  have hu : x ≤ (4:ℝ)^p :=
    (le_of_lt (lt_of_le_of_lt (le_max_left x x⁻¹) hp)).trans (nat_le_four_pow p)
  have hi : x⁻¹ ≤ (4:ℝ)^p :=
    (le_of_lt (lt_of_le_of_lt (le_max_right x x⁻¹) hp)).trans (nat_le_four_pow p)
  refine ⟨p,hu,?_⟩
  calc
    1 = x⁻¹*x := by rw [inv_mul_cancel₀ (ne_of_gt hx)]
    _ ≤ (4:ℝ)^p*x := mul_le_mul_of_nonneg_right hi hx.le

end NLARootDyadicNormEstimate
end
