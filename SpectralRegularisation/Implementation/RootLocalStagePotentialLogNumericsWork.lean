module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section

/-! Rational logarithm bounds from Real.log_le_sub_one_of_pos. All16
telescoping inequalities and rational certificates are kernel checked;
there is no floating-point or native-execution trust. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation
open scoped BigOperators Matrix.Norms.L2Operator

theorem logarithm_step (x : ℝ) (hx : 0<x) :
    Real.log x-Real.log (x+1) ≤ -1/(x+1) := by
  have hx1 : 0<x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hx1)] at h
  convert h using 1 <;> field_simp <;> ring

theorem log_two_lower : (27/40:ℝ)≤Real.log 2 := by
  have h16:=logarithm_step 16 (by norm_num)
  have h17:=logarithm_step 17 (by norm_num)
  have h18:=logarithm_step 18 (by norm_num)
  have h19:=logarithm_step 19 (by norm_num)
  have h20:=logarithm_step 20 (by norm_num)
  have h21:=logarithm_step 21 (by norm_num)
  have h22:=logarithm_step 22 (by norm_num)
  have h23:=logarithm_step 23 (by norm_num)
  have h24:=logarithm_step 24 (by norm_num)
  have h25:=logarithm_step 25 (by norm_num)
  have h26:=logarithm_step 26 (by norm_num)
  have h27:=logarithm_step 27 (by norm_num)
  have h28:=logarithm_step 28 (by norm_num)
  have h29:=logarithm_step 29 (by norm_num)
  have h30:=logarithm_step 30 (by norm_num)
  have h31:=logarithm_step 31 (by norm_num)
  norm_num at h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  have h16p : Real.log (16:ℝ)=4*Real.log (2:ℝ) := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  have h32p : Real.log (32:ℝ)=5*Real.log (2:ℝ) := by
    rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,Real.log_pow]
    norm_num
  linarith

theorem log_retention_lower : (-1/4:ℝ)≤Real.log (9/10:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10/9)
  have hi : Real.log (9/10:ℝ)= -Real.log (10/9:ℝ) := by
    rw [show (9/10:ℝ)=(10/9:ℝ)⁻¹ by norm_num,Real.log_inv]
  linarith

theorem phase_radius_square (p : Parameters) (x : Point p.n) (F F0 : CMatrix p.n)
    (A : ℕ) (c0 z : ℂ) (phase : PhaseChoice p x F F0 A c0 z) : ‖z‖^2≤2 := by
  have hJ : (4:ℝ)≤((2*p.n+64*A:ℕ):ℝ) := by
    exact_mod_cast (by have:=p.order;omega : 4≤2*p.n+64*A)
  have hpos : (0:ℝ)<500*((2*p.n+64*A:ℕ):ℝ) := by positivity
  have hinv : 1/(500*((2*p.n+64*A:ℕ):ℝ))≤1/2000 :=
    (div_le_iff₀ hpos).2 (by nlinarith)
  have hz := phase.radius.2
  nlinarith [norm_nonneg z]

theorem phase_penalty_bound (p : Parameters) (x : Point p.n) (F F0 : CMatrix p.n)
    (A : ℕ) (c0 z : ℂ) (phase : PhaseChoice p x F F0 A c0 z)
    (hNominal : frobeniusSquared F0≤1) :
    nu p*p.radius^2*‖z‖^2*frobeniusSquared F0≤(paperM p.n p.depth:ℝ)/(2:ℝ)^15 := by
  have hz := phase_radius_square p x F F0 A c0 z phase
  have hν := le_of_lt (nu_positive p)
  have hf := frobeniusSquared_nonneg F0
  have hprod : ‖z‖^2*frobeniusSquared F0≤2 := by nlinarith
  have hbase : 0≤nu p*p.radius^2 := mul_nonneg hν (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hprod hbase
  have hcap := nu_radius p
  nlinarith

end NLARootLocalStagePotential
end
