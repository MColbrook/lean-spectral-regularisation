module

public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionBoundsWork
public import SpectralRegularisation.Implementation.RootSeedPolePrecisionNatWork

@[expose] public section

/-! Convert the explicit triangular-substitution condition bound to the
paper's initial dyadic cap. Only exact rational/power inequalities are used.
The input dyadic cover will come from the executed precision counter. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularSubstitutionDyadic
open NLARootSeedTriangularSubstitutionBounds

theorem cover_dimension (n L : ℕ) (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) : (n:ℝ) ≤ (2:ℝ)^L := by
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hMul := mul_le_mul_of_nonneg_left hu hn
  have hStep : (n:ℝ) ≤ 64*(n:ℝ)/delta := (le_div_iff₀ hd).mpr (by nlinarith only [hn,hMul])
  exact hStep.trans hCover

theorem cover_level_positive (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) : 1 ≤ L := by
  by_contra hL
  have hzero : L=0 := by omega
  rw [hzero,pow_zero] at hCover
  have hh := (div_le_iff₀ hd).mp hCover
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith only [hh,hnR,hu]

theorem growth_cover (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    growth n 4 (delta/(8*(n:ℝ))) ≤ (2:ℝ)^(2*L) := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hnNe : (n:ℝ) ≠ 0 := by linarith
  have hD : 0 < delta/(8*(n:ℝ)) := by positivity
  have he : growth n 4 (delta/(8*(n:ℝ)))=1+32*(n:ℝ)^2/delta := by
    unfold growth
    field_simp [ne_of_gt hd,hnNe] <;> ring
  have hBasic : 1+32*(n:ℝ)^2/delta ≤ (n:ℝ)*(64*(n:ℝ)/delta) := by
    calc
      _=(delta+32*(n:ℝ)^2)/delta := by field_simp [ne_of_gt hd] <;> ring
      _ ≤ (64*(n:ℝ)^2)/delta := div_le_div_of_nonneg_right
        (by nlinarith only [hu,hnR,sq_nonneg ((n:ℝ)-2)]) hd.le
      _=(n:ℝ)*(64*(n:ℝ)/delta) := by ring
  have hN := cover_dimension n L delta hd hu hCover
  calc
    _=1+32*(n:ℝ)^2/delta := he
    _ ≤ (n:ℝ)*(64*(n:ℝ)/delta) := hBasic
    _ ≤ (n:ℝ)*(2:ℝ)^L := mul_le_mul_of_nonneg_left hCover hn0
    _ ≤ (2:ℝ)^L*(2:ℝ)^L := mul_le_mul_of_nonneg_right hN (by positivity)
    _=(2:ℝ)^(2*L) := by rw [←pow_add]; congr 1; omega

theorem scale_cover (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    scale n 4 (delta/(8*(n:ℝ))) ≤ (2:ℝ)^(4*n*(L+1)) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN := cover_dimension n L delta hd hu hCover
  have hGrowth := growth_cover n L delta hn hd hu hCover
  have hGrow0 : 0 ≤ growth n 4 (delta/(8*(n:ℝ))) :=
    zero_le_one.trans (growth_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity))
  have hPlus : (n:ℝ)+1 ≤ (2:ℝ)^(L+1) := by
    have hh := add_le_add hN (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^L)
    rw [pow_succ]
    nlinarith only [hh]
  have hPower : (growth n 4 (delta/(8*(n:ℝ))))^n ≤ ((2:ℝ)^(2*L))^n := by
    gcongr
  have hNL : L ≤ n*L := by
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ n by omega)
  have hExp : (L+1)+(2*L)*n ≤ 4*n*(L+1) := by nlinarith only [hNL,hn]
  calc
    _ ≤ (2:ℝ)^(L+1)*((2:ℝ)^(2*L))^n :=
      mul_le_mul hPlus hPower (pow_nonneg hGrow0 _) (by positivity)
    _=(2:ℝ)^((L+1)+(2*L)*n) := by rw [←pow_mul,←pow_add]
    _ ≤ (2:ℝ)^(4*n*(L+1)) := pow_le_pow_right₀ (by norm_num) hExp

theorem exponent_margin (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    (4*n*(L+1))*(4*n+1)+1 ≤ 64*n*n*L := by
  have hL2 : L+1 ≤ 2*L := by omega
  have hn5 : 4*n+1 ≤ 5*n := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (4*n) hL2) hn5
  have hnL : 1 ≤ n*n*L :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  nlinarith only [hm,hnL]

theorem condition_cap (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1) ≤ (2:ℝ)^((256*n*L)^8) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hScale := scale_cover n L delta hn hd hu hCover
  have hS0 : 0 ≤ scale n 4 (delta/(8*(n:ℝ))) :=
    zero_le_one.trans (scale_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity))
  have hp : (scale n 4 (delta/(8*(n:ℝ))))^(4*n+1) ≤ ((2:ℝ)^(4*n*(L+1)))^(4*n+1) := by
    gcongr
  have hL := cover_level_positive n L delta hn hd hu hCover
  have hBits : 64*n*n*L ≤ (256*n*L)^8 := by
    simpa only [Nat.sub_add_cancel hL] using NLARootSeedPolePrecision.bits_dominate_jitter n (L-1) hn
  calc
    _ ≤ 2*((2:ℝ)^(4*n*(L+1)))^(4*n+1) :=
      mul_le_mul (by norm_num : (51/50:ℝ) ≤ 2) hp (pow_nonneg hS0 _) (by norm_num)
    _=(2:ℝ)^((4*n*(L+1))*(4*n+1)+1) := by rw [←pow_mul,pow_succ]; ring
    _ ≤ (2:ℝ)^(64*n*n*L) := pow_le_pow_right₀ (by norm_num) (exponent_margin n L hn hL)
    _ ≤ (2:ℝ)^((256*n*L)^8) := pow_le_pow_right₀ (by norm_num) hBits

end NLARootSeedTriangularSubstitutionDyadic
end
