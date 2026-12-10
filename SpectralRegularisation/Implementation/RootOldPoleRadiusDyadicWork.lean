module

public import SpectralRegularisation.Implementation.RootOldPoleDyadicScaleWork
public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionDyadicWork

@[expose] public section

/-! The paper's largest dyadic squared-radius condition yields a lower
bound without a square-root instruction. Maximality is the next-dyadic
failed comparison, not a numerical oracle. Its executed selector remains
a separate producer. The same original delta/L/H are used throughout. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleRadiusDyadic
open NLARootOldPoleDyadicScale NLARootSeedTriangularSubstitutionDyadic
  NLARootOldPoleDiscriminant

theorem level_le_power (L : ℕ) : (L:ℝ) ≤ (2:ℝ)^L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    have hOne : (1:ℝ) ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
    simp only [Nat.cast_succ,pow_succ]
    linarith only [ih,hOne]

theorem delta_lower_cover {n L : ℕ} (delta : ℝ) (hn : 1 ≤ n) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) : ((2:ℝ)^L)⁻¹ ≤ delta := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h:= (div_le_iff₀ hd).mp hCover
  rw [←one_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^L)).mpr
  nlinarith only [h,hN]

theorem denominator_upper {n L : ℕ} (a : ℕ) (hN : (n:ℝ) ≤ (2:ℝ)^L) :
    (2:ℝ)^a*(n:ℝ)^2*(L:ℝ) ≤ (2:ℝ)^(a+3*L) := by
  have hN0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  calc
    _ ≤ (2:ℝ)^a*((2:ℝ)^L)^2*(2:ℝ)^L :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hN 2) (by positivity))
        (level_le_power L) (Nat.cast_nonneg L) (by positivity)
    _=(2:ℝ)^(a+3*L) := by
      simp only [←pow_mul,←pow_add]
      congr 1
      omega

theorem eta_lower {n L : ℕ} (delta : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    ((2:ℝ)^(30+4*L))⁻¹ ≤ delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)) := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL0 : (0:ℝ)<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have h:=div_lower_dyadic delta ((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)) L (30+3*L)
    (delta_lower_cover delta hn hd hCover) (by positivity)
    (denominator_upper 30 (cover_dimension n L delta hd hu hCover))
  simpa only [show L+(30+3*L)=30+4*L by omega] using h

theorem radius_lower {n L m : ℕ} (delta radius : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : 0 < delta) (hu : delta ≤ 1)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) (hr : 0 < radius) (hrOne : radius ≤ 1)
    (hNext : delta^2*(m:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ)) < (2*radius)^2) :
    ((2:ℝ)^(42+5*L))⁻¹ ≤ radius := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL0 : (0:ℝ)<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hM : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hNum : ((2:ℝ)^(2*L))⁻¹ ≤ delta^2*(m:ℝ) := by
    calc
      _=(((2:ℝ)^L)⁻¹)^2 := by rw [show 2*L=L*2 by omega,pow_mul,inv_pow]
      _ ≤ delta^2 := pow_le_pow_left₀ (by positivity) (delta_lower_cover delta hn hd hCover) 2
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM (sq_nonneg delta)
  have hLower:=div_lower_dyadic (delta^2*(m:ℝ)) ((2:ℝ)^40*(n:ℝ)^2*(L:ℝ))
    (2*L) (40+3*L) hNum (by positivity)
    (denominator_upper 40 (cover_dimension n L delta hd hu hCover))
  have hSquare : radius^2 ≤ radius := by
    simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left hrOne hr.le
  have hFour : ((2:ℝ)^(40+5*L))⁻¹ ≤ 4*radius := by
    have h:=hLower.trans hNext.le
    rw [show 2*L+(40+3*L)=40+5*L by omega] at h
    nlinarith only [h,hSquare]
  calc
    _=((2:ℝ)^(40+5*L))⁻¹/4 := by
      rw [show 42+5*L=(40+5*L)+2 by omega,pow_add,mul_inv_rev]
      norm_num
      ring
    _ ≤ radius := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by simpa only [mul_comm] using hFour)

theorem minimum_lower {n L m : ℕ} (delta radius : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : 0 < delta) (hu : delta ≤ 1)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) (hr : 0 < radius) (hrOne : radius ≤ 1)
    (hNext : delta^2*(m:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ)) < (2*radius)^2) :
    ((2:ℝ)^(42+5*L))⁻¹ ≤ min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ))) := by
  apply le_min
  · exact radius_lower delta radius hn hL hm hd hu hCover hr hrOne hNext
  · exact (reciprocal_pow_antitone _ _ (by omega : 30+4*L ≤ 42+5*L)).trans
      (eta_lower delta hn hL hd hu hCover)

end NLARootOldPoleRadiusDyadic
end
