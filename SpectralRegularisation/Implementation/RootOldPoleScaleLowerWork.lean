module

public import SpectralRegularisation.Implementation.RootOldPoleInitialBoundsWork

@[expose] public section

/-! Lower bounds for the field-only direction scales. The operator norm
is the L2 norm used by the manuscript. Entry bounds and finite sums are
ordinary kernel-checked reuse; no floating-point execution is trusted. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleScaleLower
open DeterministicSpectralRegularisation Matrix NLARootOldPoleFrobenius
open scoped BigOperators Matrix.Norms.L2Operator

theorem frobenius_from_norm {n : ℕ} (A : CMatrix n) (M : ℝ)
    (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) :
    frobeniusSquared A ≤ (n:ℝ)^2*M^2 := by
  unfold frobeniusSquared
  calc
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,M^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) ((NLAResolventCofactorCaps.entry_le_operatorNorm A i j).trans hA) 2
    _=_ := by simp;ring

theorem field_scale_lower {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n) (M : ℝ)
    (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) :
    ((n:ℝ)*(1+(n:ℝ)^2*M^2))⁻¹ ≤ fieldScale A := by
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hD : (0:ℝ)<(n:ℝ)*(1+frobeniusSquared A) := by
    have hF:=frobeniusSquared_nonneg A
    positivity
  unfold fieldScale
  exact inv_anti₀ hD (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (frobenius_from_norm A M hM hA)) hN.le)

theorem field_denominator_dyadic {n L D : ℕ} (hn : 1 ≤ n)
    (hN : (n:ℝ) ≤ (2:ℝ)^L) (A : CMatrix n) (hA : ‖A‖ ≤ (2:ℝ)^D) :
    (n:ℝ)*(1+frobeniusSquared A) ≤ (2:ℝ)^(3*L+2*D+1) := by
  have hN1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hPower : (1:ℝ) ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hSq : (1:ℝ) ≤ (n:ℝ)^2*((2:ℝ)^D)^2 := by
    have hN2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hN1
    have hP2 : (1:ℝ) ≤ ((2:ℝ)^D)^2 := one_le_pow₀ hPower
    simpa only [one_mul] using mul_le_mul hN2 hP2 zero_le_one (sq_nonneg (n:ℝ))
  have hF:=frobenius_from_norm A ((2:ℝ)^D) (by positivity) hA
  calc
    _ ≤ (n:ℝ)*(2*((n:ℝ)^2*((2:ℝ)^D)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      linarith only [hSq,hF]
    _=2*(n:ℝ)^3*((2:ℝ)^D)^2 := by ring
    _ ≤ 2*((2:ℝ)^L)^3*((2:ℝ)^D)^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hN 3) (by norm_num))
        (sq_nonneg _)
    _=(2:ℝ)^(3*L+2*D+1) := by
      simp only [←pow_mul,pow_add,pow_one]
      ring

theorem field_scale_dyadic {n L D : ℕ} (hn : 1 ≤ n)
    (hN : (n:ℝ) ≤ (2:ℝ)^L) (A : CMatrix n) (hA : ‖A‖ ≤ (2:ℝ)^D) :
    ((2:ℝ)^(3*L+2*D+1))⁻¹ ≤ fieldScale A := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hF:=frobeniusSquared_nonneg A
  have hD : (0:ℝ)<(n:ℝ)*(1+frobeniusSquared A) := by positivity
  exact inv_anti₀ hD (field_denominator_dyadic hn hN A hA)

end NLARootOldPoleScaleLower
end
