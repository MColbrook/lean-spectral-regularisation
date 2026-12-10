module

public import SpectralRegularisation.Implementation.RootOldPoleScaleLowerWork

@[expose] public section

/-! Exact dyadic lower estimates for the executed minimum scale. Natural
exponents describe proof-side bounds; the program still uses field
operations only. Incoming-radius history is a separate obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDyadicScale
open DeterministicSpectralRegularisation NLARootOldPoleDiscriminant

theorem reciprocal_pow_antitone (a b : ℕ) (hab : a ≤ b) :
    ((2:ℝ)^b)⁻¹ ≤ ((2:ℝ)^a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hab)

theorem div_lower_dyadic (x denominator : ℝ) (a b : ℕ)
    (hx : ((2:ℝ)^a)⁻¹ ≤ x) (hd : 0 < denominator) (hUpper : denominator ≤ (2:ℝ)^b) :
    ((2:ℝ)^(a+b))⁻¹ ≤ x/denominator := by
  have he : ((2:ℝ)^(a+b))⁻¹=((2:ℝ)^a)⁻¹/((2:ℝ)^b) := by
    simp only [pow_add,mul_inv_rev,div_eq_mul_inv];ring
  rw [he]
  exact (div_le_div_of_nonneg_left (by positivity) hd hUpper).trans
    (div_le_div_of_nonneg_right hx hd.le)

theorem starter_scale_dyadic {n L e g : ℕ} (hn : 1 ≤ n)
    (hN : (n:ℝ) ≤ (2:ℝ)^L) (h G0 : ℝ)
    (hh : ((2:ℝ)^e)⁻¹ ≤ h) (hG : ((2:ℝ)^g)⁻¹ ≤ G0) :
    ((2:ℝ)^(e+g+10+13*L+3*(n*(n-1))))⁻¹ ≤ starterScale n h G0 := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hRadiusDen : (n:ℝ)^10 ≤ (2:ℝ)^(10*L) := by
    simpa only [pow_mul,Nat.mul_comm] using pow_le_pow_left₀ hN0.le hN 10
  have hDiscDen : 1024*(n:ℝ)^3*(8:ℝ)^(n*(n-1)) ≤
      (2:ℝ)^(10+3*L+3*(n*(n-1))) := by
    calc
      _ ≤ 1024*((2:ℝ)^L)^3*(8:ℝ)^(n*(n-1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0.le hN 3) (by norm_num)) (by positivity)
      _=_ := by
        rw [show (1024:ℝ)=(2:ℝ)^10 by norm_num,show (8:ℝ)=(2:ℝ)^3 by norm_num]
        simp only [←pow_mul,←pow_add]
        congr 1
        omega
  have hRadius:=div_lower_dyadic h ((n:ℝ)^10) e (10*L) hh (by positivity) hRadiusDen
  have hDisc:=div_lower_dyadic G0 (1024*(n:ℝ)^3*(8:ℝ)^(n*(n-1))) g
    (10+3*L+3*(n*(n-1))) hG (by positivity) hDiscDen
  unfold starterScale
  apply le_min
  · exact (reciprocal_pow_antitone _ _ (by omega : e+10*L ≤ e+g+10+13*L+3*(n*(n-1)))).trans hRadius
  · exact (reciprocal_pow_antitone _ _ (by omega : g+(10+3*L+3*(n*(n-1))) ≤
      e+g+10+13*L+3*(n*(n-1)))).trans hDisc

theorem gap_G0_dyadic {n L : ℕ} (delta : ℝ) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) (hn : 1 ≤ n) :
    ((2:ℝ)^(L*(n*(n-1))+4))⁻¹ ≤ (delta/(8*(n:ℝ)))^(n*(n-1))/16 := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCoverMul : 64*(n:ℝ) ≤ (2:ℝ)^L*delta := (div_le_iff₀ hd).mp hCover
  have hGap : ((2:ℝ)^L)⁻¹ ≤ delta/(8*(n:ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ))).mpr
    apply (inv_mul_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^L)).mpr
    nlinarith only [hCoverMul,hN0]
  have hp:=pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((2:ℝ)^L)⁻¹) hGap (n*(n-1))
  have h:=div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 16)
  convert h using 1
  simp only [pow_add,pow_mul,inv_pow,mul_inv_rev,div_eq_mul_inv]
  norm_num
  ring

end NLARootOldPoleDyadicScale
end
