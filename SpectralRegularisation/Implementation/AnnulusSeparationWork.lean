module

/- Rational, proof-producing constants for manuscript Lemma 3.7.
   All powers and reciprocals here are mathematical analysis, not RAM opcodes. -/
public import SpectralRegularisation.Implementation.AnnulusNumericsWork

@[expose] public section

noncomputable section
namespace NLAAnnulusSeparation
open NLARootRadiusNumerics NLAAnnulusNumerics

def separation (m : ℕ) : ℝ := (psi m-1)/(psi m+1)

theorem separation_positive {m : ℕ} (hm : 0 < m) : 0 < separation m := by
  unfold separation
  exact div_pos (by linarith [one_lt_psi hm]) (by linarith [psi_positive hm])

theorem separation_lower {m : ℕ} (hm : 2 ≤ m) :
    (2^22*(m:ℝ))⁻¹ ≤ separation m := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  unfold separation psi
  field_simp
  norm_num
  nlinarith [sq_nonneg ((m:ℝ)-1)]

theorem shell_ratio {m : ℕ} (hm : 2 ≤ m) :
    (psi m*(1+4*relativeRadiusError m))^(m+1) ≤ 1+4*(2:ℝ)^(-20:ℤ) := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  let x : ℝ := (2^20*(m:ℝ))⁻¹
  let y : ℝ := 4*relativeRadiusError m
  have hx : 0 ≤ x := by dsimp [x];positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [←one_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^20*(m:ℝ))).mpr
    norm_num
    linarith
  have hy : 0 ≤ y := by dsimp [y,relativeRadiusError];positivity
  have hyx : y ≤ x/16 := by
    dsimp [y,x,relativeRadiusError]
    field_simp
    norm_num
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  have hxy : x*y ≤ y := by nlinarith
  have hz : 0 ≤ x+y+x*y := by positivity
  have hzUpper : x+y+x*y ≤ 9/8*x := by nlinarith
  have hnx : ((m+1:ℕ):ℝ)*x ≤ 3/(2*2^20) := by
    dsimp [x]
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^20*(m:ℝ))).mpr
    push_cast
    norm_num
    linarith
  have hn : ((m+1:ℕ):ℝ)*(x+y+x*y) ≤ 2*(2:ℝ)^(-20:ℤ) := by
    have ht := mul_le_mul_of_nonneg_left hzUpper (Nat.cast_nonneg (m+1) : (0:ℝ) ≤ (m+1:ℕ))
    norm_num at ht hnx ⊢
    nlinarith
  have hSmall : ((m+1:ℕ):ℝ)*(x+y+x*y) < 1 := by norm_num at hn ⊢;linarith
  have hDen : 0 < 1-((m+1:ℕ):ℝ)*(x+y+x*y) := by linarith
  have hInv : (1-((m+1:ℕ):ℝ)*(x+y+x*y))⁻¹ ≤ 1+4*(2:ℝ)^(-20:ℤ) := by
    rw [←one_div]
    apply (div_le_iff₀ hDen).mpr
    norm_num at hn ⊢
    linarith
  have hp := (power_one_add_le_inverse (m+1) (x+y+x*y) hz hSmall).trans hInv
  have hBase : psi m*(1+4*relativeRadiusError m) = 1+(x+y+x*y) := by
    dsimp [psi,x,y]
    ring
  simpa only [hBase] using hp

theorem annulus_outer_lt_four_eta {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m)
    {eta : ℝ} (he : 0 < eta) : 2*eta*psi m^(3*j+1) < 4*eta := by
  have hn : 3*j+1 ≤ 4*m := by omega
  have hp := psi_power_lt_two hm hn
  nlinarith

theorem zero_enclosure_below_annuli {m j : ℕ} (hm : 2 ≤ m)
    {eta : ℝ} (he : 0 < eta) :
    (1+relativeRadiusError m)*eta < 2*eta*psi m^(3*j) := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hRho : relativeRadiusError m < 1 := by
    unfold relativeRadiusError
    rw [←one_div]
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2^35*(m:ℝ)^2)).mpr
    norm_num
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  have hp : 1 ≤ psi m^(3*j) := one_le_pow₀ (by linarith [one_lt_psi (by omega : 0 < m)])
  nlinarith

end NLAAnnulusSeparation
end
