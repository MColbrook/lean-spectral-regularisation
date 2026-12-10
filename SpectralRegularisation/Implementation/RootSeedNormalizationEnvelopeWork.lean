module

public import SpectralRegularisation.Implementation.RootSeedInitialEnvelopeWork

@[expose] public section

/-! Explicit slack in the paper's original seed H. Rescaling each right
eigenvector and its dual row costs at most an extra2*n in the norm bounds;
this factor fits the original exponent, without replacing the paper's H. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizationEnvelope
open NLARootSeedTriangularSubstitutionBounds NLARootSeedTriangularSubstitutionDyadic

theorem condition_small_exponent (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1) ≤ (2:ℝ)^(64*n*n*L) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hS0 : 0 ≤ scale n 4 (delta/(8*(n:ℝ))) :=
    zero_le_one.trans (scale_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity))
  have hScale := scale_cover n L delta hn hd hu hCover
  have hp : (scale n 4 (delta/(8*(n:ℝ))))^(4*n+1) ≤ ((2:ℝ)^(4*n*(L+1)))^(4*n+1) := by
    gcongr
  calc
    _ ≤ 2*((2:ℝ)^(4*n*(L+1)))^(4*n+1) :=
      mul_le_mul (by norm_num : (51/50:ℝ) ≤ 2) hp (pow_nonneg hS0 _) (by norm_num)
    _=(2:ℝ)^((4*n*(L+1))*(4*n+1)+1) := by rw [←pow_mul,pow_succ];ring
    _ ≤ (2:ℝ)^(64*n*n*L) := pow_le_pow_right₀ (by norm_num)
      (exponent_margin n L hn (cover_level_positive n L delta hn hd hu hCover))

theorem normalization_exponent_margin (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    (L+1)+64*n*n*L ≤ 128*n*n*L ∧ 128*n*n*L ≤ (256*n*L)^8 := by
  have hnSquare : 4 ≤ n*n := by nlinarith only [hn]
  have hLower := Nat.mul_le_mul_right L hnSquare
  have hLSquare : L ≤ L^2 := by nlinarith only [hL]
  have hNL := Nat.mul_le_mul_left (n*n) hLSquare
  have hBase : 1 ≤ 256*n*L := by nlinarith only [hn,hL]
  have hPow : (256*n*L)^2 ≤ (256*n*L)^8 := pow_le_pow_right₀ hBase (by decide)
  constructor
  · nlinarith only [hLower,hL]
  · have hSquare : 128*n*n*L ≤ (256*n*L)^2 := by nlinarith only [hNL]
    exact hSquare.trans hPow

theorem scaled_condition_cap (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (2*(n:ℝ))*((51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1)) ≤
      (2:ℝ)^((256*n*L)^8) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hS0 : 0 ≤ scale n 4 (delta/(8*(n:ℝ))) :=
    zero_le_one.trans (scale_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity))
  have hSmall := condition_small_exponent n L delta hn hd hu hCover
  have hDimension := cover_dimension n L delta hd hu hCover
  have hDim : 2*(n:ℝ) ≤ (2:ℝ)^(L+1) := by
    rw [pow_succ]
    nlinarith only [hDimension]
  have hL := cover_level_positive n L delta hn hd hu hCover
  have hExp := normalization_exponent_margin n L hn hL
  calc
    _ ≤ (2:ℝ)^(L+1)*(2:ℝ)^(64*n*n*L) :=
      mul_le_mul hDim hSmall (by positivity) (by positivity)
    _=(2:ℝ)^((L+1)+64*n*n*L) := (pow_add _ _ _).symm
    _ ≤ (2:ℝ)^(128*n*n*L) := pow_le_pow_right₀ (by norm_num) hExp.1
    _ ≤ (2:ℝ)^((256*n*L)^8) := pow_le_pow_right₀ (by norm_num) hExp.2

end NLARootSeedNormalizationEnvelope
end
