module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! The full ordered-discriminant cap and seed gap lower bound imply the
original potential budget. Accepted Solution supplies the matrix norm cap;
all logarithmic inequalities below are ordinary kernel-checked proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation
open scoped BigOperators Matrix.Norms.L2Operator

theorem level_two (p : Parameters) : 2≤p.L := by
  by_contra h
  have hOne : p.L=1 := by have:=p.level_positive;omega
  have hc := p.level_cover
  rw [hOne] at hc
  norm_num at hc
  have hn : (2:ℝ)≤p.n := by exact_mod_cast p.order
  have hc' := (div_le_iff₀ p.delta_positive).mp hc
  nlinarith [p.delta_half]

theorem seed_scale_dyadic (p : Parameters) :
    ((2:ℝ)^p.L)⁻¹ ≤ p.delta/(8*(p.n:ℝ)) := by
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hp : (0:ℝ)<(2:ℝ)^p.L := by positivity
  have hc := (div_le_iff₀ p.delta_positive).mp p.level_cover
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hn)).2
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hp).2
  nlinarith

theorem ordered_difference_count_lt (p : Parameters) : (d p:ℝ)<(p.n:ℝ)^2 := by
  have hNat : d p<p.n^2 := by
    unfold d
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by have:=p.order;omega) (by decide))
      (by have:=p.order;omega)
  exact_mod_cast hNat

theorem potential_upper (p : Parameters) (Bseed : CMatrix p.n) (x : Point p.n)
    (hSeed : (p.delta/(8*(p.n:ℝ)))^(d p) ≤ ‖Bseed.charpoly.discr‖)
    (hCurrentNonzero : x.B.charpoly.discr≠0) (hNorm : ‖x.B‖ ≤ 2) :
    potential p x-Real.log ‖Bseed.charpoly.discr‖ < 2*(p.n:ℝ)^2*(p.L:ℝ) := by
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hL : (2:ℝ)≤p.L := by exact_mod_cast level_two p
  have ha : 0<p.delta/(8*(p.n:ℝ)) := div_pos p.delta_positive (by positivity)
  have hcur : 0<‖x.B.charpoly.discr‖ := norm_pos_iff.mpr hCurrentNonzero
  have hseed : 0<‖Bseed.charpoly.discr‖ := (pow_pos ha _).trans_le hSeed
  have hcap := charpoly_discriminant_norm_le_four_pow (by have:=p.order;omega) x.B hNorm
  have hcurLog := Real.log_le_log hcur hcap
  have hseedLog := Real.log_le_log (pow_pos ha (d p)) hSeed
  have hscaleLog := Real.log_le_log (inv_pos.mpr (by positivity : (0:ℝ)<(2:ℝ)^p.L))
    (seed_scale_dyadic p)
  rw [Real.log_pow] at hseedLog
  rw [Real.log_inv,Real.log_pow] at hscaleLog
  have hfour : Real.log (4:ℝ)=2*Real.log (2:ℝ) := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  change Real.log ‖x.B.charpoly.discr‖≤Real.log ((4:ℝ)^(d p)) at hcurLog
  rw [Real.log_pow,hfour] at hcurLog
  have hlower := mul_le_mul_of_nonneg_left hscaleLog (Nat.cast_nonneg (d p): (0:ℝ)≤d p)
  have hpen : 0≤nu p*frobeniusSquared x.E := by
    have hf := frobeniusSquared_nonneg x.E
    unfold nu
    positivity
  have htwo : Real.log (2:ℝ)≤1 := by
    have h:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hd0 : (0:ℝ)≤d p := Nat.cast_nonneg _
  have hbudget : potential p x-Real.log ‖Bseed.charpoly.discr‖≤
      (d p:ℝ)*((p.L:ℝ)+2)*Real.log (2:ℝ) := by
    unfold potential
    nlinarith
  calc
    potential p x-Real.log ‖Bseed.charpoly.discr‖ ≤
      (d p:ℝ)*((p.L:ℝ)+2)*Real.log (2:ℝ) := hbudget
    _ ≤ (d p:ℝ)*((p.L:ℝ)+2) := by nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ)≤(p.L:ℝ)+2)]
    _ ≤ (d p:ℝ)*(2*(p.L:ℝ)) := by nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ)≤(p.L:ℝ)-2)]
    _ < (p.n:ℝ)^2*(2*(p.L:ℝ)) :=
      mul_lt_mul_of_pos_right (ordered_difference_count_lt p) (by positivity)
    _ = 2*(p.n:ℝ)^2*(p.L:ℝ) := by ring

end NLARootLocalStagePotential
end
