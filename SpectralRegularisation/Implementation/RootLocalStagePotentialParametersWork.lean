module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Exact scalar budgets for the original local-stage policy. The floor/k
specifications are attributed reuse of the checked Phase79 producer; no
floor, power table, or comparison certificate is a machine input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation
open scoped BigOperators Matrix.Norms.L2Operator

theorem paperM_bounds (p : Parameters) :
    1 ≤ paperM p.n p.depth ∧ paperM p.n p.depth ≤ p.n :=
  NLARootPhaseParameters.phaseM_bounds p.n (if p.n<2^20 then 2 else p.depth) p.order

theorem paperM_accelerated_lower (p : Parameters) (h : accelerated p) :
    2^15 ≤ paperM p.n p.depth := by
  have hGate : ¬p.n<2^20 := not_lt_of_ge h.2
  simp only [paperM,if_neg hGate]
  by_cases h0 : p.depth=0
  · rw [h0]
    apply (NLARootPhaseParameters.phaseM_zero_spec p.n p.order).2.2.2.2
    calc
      (2^15:ℕ)^1000 = (2:ℕ)^(15*1000) := (pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(20*947) := pow_le_pow_right₀ (by decide) (by decide)
      _ = (2^20:ℕ)^947 := pow_mul _ _ _
      _ ≤ p.n^947 := pow_le_pow_left₀ (Nat.zero_le _) h.2 _
  · have h1 : p.depth=1 := by unfold accelerated at h;omega
    rw [h1]
    apply (NLARootPhaseParameters.phaseM_one_spec p.n p.order).2.2.2.2
    calc
      (2^15:ℕ)^50 = (2:ℕ)^(15*50) := (pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(20*39) := pow_le_pow_right₀ (by decide) (by decide)
      _ = (2^20:ℕ)^39 := pow_mul _ _ _
      _ ≤ p.n^39 := pow_le_pow_left₀ (Nat.zero_le _) h.2 _

theorem nu_positive (p : Parameters) : 0<nu p := by
  have hd := p.delta_positive
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hL : (0:ℝ)<p.L := by exact_mod_cast (by have:=p.level_positive;omega : 0<p.L)
  unfold nu
  positivity

theorem eta_positive (p : Parameters) : 0<eta p := by
  have hd := p.delta_positive
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hL : (0:ℝ)<p.L := by exact_mod_cast (by have:=p.level_positive;omega : 0<p.L)
  unfold eta
  positivity

theorem G0_positive (p : Parameters) : 0<G0 p := by
  have hd := p.delta_positive
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  unfold G0
  positivity

theorem T_eta (p : Parameters) : (T p:ℝ)*eta p=p.delta/(2:ℝ)^14 := by
  have hn : (p.n:ℝ)≠0 := by exact_mod_cast (by have:=p.order;omega : p.n≠0)
  have hL : (p.L:ℝ)≠0 := by exact_mod_cast (by have:=p.level_positive;omega : p.L≠0)
  unfold T eta
  push_cast
  field_simp
  <;> norm_num
  <;> ring

theorem radius_square_coarse (p : Parameters) : p.radius^2 ≤ p.delta^2/(2:ℝ)^40 := by
  have hn : (1:ℝ)≤p.n := by exact_mod_cast (by have:=p.order;omega : 1≤p.n)
  have hL : (1:ℝ)≤p.L := by exact_mod_cast p.level_positive
  have hn0 : (0:ℝ)<p.n := by linarith
  have hL0 : (0:ℝ)<p.L := by linarith
  have hm : (paperM p.n p.depth:ℝ)≤p.n := by exact_mod_cast (paperM_bounds p).2
  have hnn : (p.n:ℝ)≤(p.n:ℝ)^2 := by nlinarith
  have hnnL : (p.n:ℝ)^2≤(p.n:ℝ)^2*(p.L:ℝ) :=
    le_mul_of_one_le_right (sq_nonneg _) hL
  have hm2 : (paperM p.n p.depth:ℝ)≤(p.n:ℝ)^2*(p.L:ℝ) := hm.trans (hnn.trans hnnL)
  have hden : 0<(2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ) := by positivity
  calc
    p.radius^2 ≤ p.delta^2*(paperM p.n p.depth:ℝ)/
      ((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ)) := p.radius_feasible
    _ ≤ p.delta^2*((p.n:ℝ)^2*(p.L:ℝ))/((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)) (le_of_lt hden)
    _ = p.delta^2/(2:ℝ)^40 := by field_simp

theorem radius_small (p : Parameters) : 2*p.radius < p.delta/(2:ℝ)^18 := by
  have hr := p.radius_positive
  have hd0 := p.delta_positive
  apply (sq_lt_sq₀ (by positivity : (0:ℝ)≤2*p.radius)
    (by positivity : (0:ℝ)≤p.delta/(2:ℝ)^18)).mp
  have h := radius_square_coarse p
  have hd := sq_pos_of_pos p.delta_positive
  norm_num at h ⊢
  nlinarith

theorem nu_radius (p : Parameters) :
    2*nu p*p.radius^2 ≤ (paperM p.n p.depth:ℝ)/(2:ℝ)^15 := by
  have hd := p.delta_positive
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hL : (0:ℝ)<p.L := by exact_mod_cast (by have:=p.level_positive;omega : 0<p.L)
  have hden : 0<(2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ) := by positivity
  have hs := (le_div_iff₀ hden).mp p.radius_feasible
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<(2:ℝ)^15)).2
  calc
    2*nu p*p.radius^2*(2:ℝ)^15 =
      p.radius^2*((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ))/p.delta^2 := by unfold nu;norm_num;ring
    _ ≤ (p.delta^2*(paperM p.n p.depth:ℝ))/p.delta^2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = (paperM p.n p.depth:ℝ) := by field_simp

theorem parameter_budgets (p : Parameters) :
    1 ≤ paperM p.n p.depth ∧ paperM p.n p.depth ≤ p.n ∧
    0 < nu p ∧ 0 < eta p ∧ 0 < G0 p ∧
    (T p:ℝ)*eta p=p.delta/(2:ℝ)^14 ∧
    2*nu p*p.radius^2 ≤ (paperM p.n p.depth:ℝ)/(2:ℝ)^15 ∧
    2*p.radius < p.delta/(2:ℝ)^18 ∧
    (accelerated p → 2^15 ≤ paperM p.n p.depth) := by
  exact ⟨(paperM_bounds p).1,(paperM_bounds p).2,nu_positive p,eta_positive p,
    G0_positive p,T_eta p,nu_radius p,radius_small p,paperM_accelerated_lower p⟩

end NLARootLocalStagePotential
end
