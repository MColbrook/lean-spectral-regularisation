module

public import SpectralRegularisation.Implementation.RootSeedExactJitterExecutionWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork
public import SpectralRegularisation.Implementation.RootStableResultWork

@[expose] public section

/-! Size of the actually computed jitter. All inequalities use exact real
and natural arithmetic and the already checked dyadic-power estimate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedExactJitterBounds
open DeterministicSpectralRegularisation

theorem exponent_ge (n L : ℕ) (hn : 0 < n) : n+1 ≤ 64*n^2*(L+1) := by
  have hsq : n ≤ n^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left n (by omega : 1 ≤ n)
  have hL : 64*n^2 ≤ 64*n^2*(L+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (64*n^2) (by omega : 1 ≤ L+1)
  omega

theorem total_shift_le_half (n L : ℕ) (hn : 0 < n) :
    (n:ℝ)*(1/2:ℝ)^(64*n^2*(L+1)) ≤ 1/2 := by
  have he := NLARootStableResult.half_pow_antitone (n+1) (64*n^2*(L+1)) (exponent_ge n L hn)
  calc
    _ ≤ (n:ℝ)*(1/2:ℝ)^(n+1) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)
    _ ≤ (2:ℝ)^n*(1/2:ℝ)^(n+1) :=
      mul_le_mul_of_nonneg_right (NLARootRealDyadicCount.nat_le_two_pow n) (by positivity)
    _ = 1/2 := by rw [pow_succ,←mul_assoc,←mul_pow]; norm_num

theorem actual_total_shift_le_half (n L : ℕ) (hn : 0 < n) (initial final : MachineState)
    (hN : initial.indices 91000=n) (hL : initial.indices 91010=L)
    (h : NLARootSeedExactJitter.Result initial final) :
    0 < final.registers 190 ∧ (n:ℝ)*final.registers 190 ≤ 1/2 := by
  refine ⟨h.positive,?_⟩
  rw [h.step]
  simpa only [NLARootSeedExactJitter.exponent,hN,hL] using total_shift_le_half n L hn

end NLARootSeedExactJitterBounds
end
