module

public import SpectralRegularisation.Implementation.RootCubicInverseClientWork

@[expose] public section

/-! Real cubic clock conversion for a fixed inverse kernel plus its finite
allocator. The exponent remains exactly three. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverseClock

theorem allocator_clock (n ticks : ℕ) (C : ℝ) (hn : 2 ≤ n) (hC : 0 ≤ C)
    (ht : (ticks:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^(3:ℝ)) :
    ((ticks+71:ℕ):ℝ) ≤ (C+71)*((n:ℝ)+1)^3 := by
  have hm : max 1 n=n := max_eq_right (by omega)
  rw [hm] at ht
  have hp : (n:ℝ)^(3:ℝ)=(n:ℝ)^3 := by norm_cast
  rw [hp] at ht
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hnp : (n:ℝ)^3 ≤ ((n:ℝ)+1)^3 := by gcongr <;> linarith
  have hOne : (1:ℝ) ≤ ((n:ℝ)+1)^3 := by
    have hnR : (1:ℝ) ≤ (n:ℝ)+1 := by linarith
    exact one_le_pow₀ hnR
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hnp hC]

end NLASeedTriangularInverseClock
end
