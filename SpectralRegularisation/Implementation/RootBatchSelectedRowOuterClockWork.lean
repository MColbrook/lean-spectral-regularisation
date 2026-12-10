module

public import SpectralRegularisation.Implementation.RootBatchOuterDepthOneClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootGlobalExponentBudget NLARootCubicMainLogRate

def selectedRowOuterCoefficient (I P B : ℝ) : ℝ := mixedPhaseOuterCoefficient I P B+600*P

/-- Keep the physical n*m signed-panel work separate from the smaller
moment/head exponent. Division by the genuine gain mass cancels m. -/
theorem rate_by_gain_phase_addition (n m L : ℕ) (m1 : 1≤m) (i phase P : ℝ) (hp : 0≤P) :
    rateByGain i phase n m≤
      rateByGain i (phase-P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11) n m+100*P*(n:ℝ)*(L:ℝ)^11 := by
  have mpos:(0:ℝ)<m:=by exact_mod_cast m1
  have split:100*phase/(m:ℝ)=
      100*(phase-P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11)/(m:ℝ)+100*P*(n:ℝ)*(L:ℝ)^11:=by
    field_simp
    <;>ring
  unfold rateByGain
  rw [split]
  apply max_le
  · have h:=le_max_left (100*i/(n:ℝ))
      (100*(phase-P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11)/(m:ℝ))
    exact h.trans (le_add_of_nonneg_right (show (0:ℝ)≤100*P*(n:ℝ)*(L:ℝ)^11 by positivity))
  · simpa only [add_comm] using add_le_add_right (le_max_right (100*i/(n:ℝ))
      (100*(phase-P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11)/(m:ℝ))) (100*P*(n:ℝ)*(L:ℝ)^11)

theorem selected_row_outer_surcharge (n L : ℕ) (n1 : 1≤n) (L1 : 1≤L) (P : ℝ) (hp : 0≤P) :
    (100*P*(n:ℝ)*(L:ℝ)^11)*(2*(n:ℝ)^2*(L:ℝ)+4)≤600*P*(n:ℝ)^3*(L:ℝ)^12 := by
  have N:(1:ℝ)≤n:=by exact_mod_cast n1
  have H:(1:ℝ)≤L:=by exact_mod_cast L1
  have unit:(1:ℝ)≤(n:ℝ)^2*(L:ℝ):=one_le_mul_of_one_le_of_one_le (one_le_pow₀ N) H
  have energy:2*(n:ℝ)^2*(L:ℝ)+4≤6*(n:ℝ)^2*(L:ℝ):=by linarith
  calc
    _ ≤(100*P*(n:ℝ)*(L:ℝ)^11)*(6*(n:ℝ)^2*(L:ℝ)):=by gcongr
    _ =_:=by ring

theorem mixed_scalar_with_selected_rows_power_tariff (n m L : ℕ) (n1 : 1≤n) (m1 : 1≤m) (L1 : 1≤L)
    (α ρ I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (mass : (n:ℝ)^α/2≤m) (ic : i≤I*(n:ℝ)^2*(L:ℝ)^11)
    (pc : phase≤P*((n:ℝ)^(1+ρ)+(n:ℝ)*(m:ℝ))*(L:ℝ)^11)
    (bc : bill≤B*(n:ℝ)^3*(L:ℝ)^12) :
    rateByGain i phase n m*(2*(n:ℝ)^2*(L:ℝ)+4)+bill+6000400*((n:ℝ)+1)^2*(L:ℝ)+11≤
      selectedRowOuterCoefficient I P B*(n:ℝ)^(3+max (ρ-α) 0)*(L:ℝ)^12 := by
  let less:=phase-P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11
  have pcLess:less≤P*(n:ℝ)^(1+ρ)*(L:ℝ)^11:=by dsimp [less];nlinarith only [pc]
  have base:=mixed_scalar_phase_power_tariff n m L n1 m1 L1 α ρ I P B i less bill hi hp hb mass ic pcLess bc
  have shift:=rate_by_gain_phase_addition n m L m1 i phase P hp
  change rateByGain i phase n m≤rateByGain i less n m+100*P*(n:ℝ)*(L:ℝ)^11 at shift
  have product:=mul_le_mul_of_nonneg_right shift (show (0:ℝ)≤2*(n:ℝ)^2*(L:ℝ)+4 by positivity)
  have extra:=selected_row_outer_surcharge n L n1 L1 P hp
  have N:(1:ℝ)≤n:=by exact_mod_cast n1
  have power:(n:ℝ)^3≤(n:ℝ)^(3+max (ρ-α) 0):=by
    have h:=Real.rpow_le_rpow_of_exponent_le N (show (3:ℝ)≤3+max (ρ-α) 0 by have:=le_max_right (ρ-α) 0;linarith)
    simpa using h
  have lifted:600*P*(n:ℝ)^3*(L:ℝ)^12≤600*P*(n:ℝ)^(3+max (ρ-α) 0)*(L:ℝ)^12:=by gcongr
  unfold selectedRowOuterCoefficient
  nlinarith only [base,product,extra,lifted]

theorem accelerated_mixed_with_selected_rows_power_tariff (p : Parameters) (acc : accelerated p)
    (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*((p.n:ℝ)^(1+localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      selectedRowOuterCoefficient I P B*(p.n:ℝ)^(3+max (localOverheadExponent-depthExponent p.depth) 0)*(p.L:ℝ)^12 := by
  exact mixed_scalar_with_selected_rows_power_tariff p.n (paperM p.n p.depth) p.L (by have:=p.order;omega)
    (paperM_bounds p).1 p.level_positive (depthExponent p.depth) localOverheadExponent I P B i phase bill
    hi hp hb (phase_mass_half p acc) ic pc bc

theorem depth_zero_mixed_with_selected_rows_main_log (p : Parameters) (acc : accelerated p)
    (depth : p.depth=0) (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*((p.n:ℝ)^(1+localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12)
    (level : (p.L:ℝ)≤logBudget ((p.n:ℝ)/p.delta)) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      mainLogCoefficient (selectedRowOuterCoefficient I P B) 12*((p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12) := by
  have raw:=accelerated_mixed_with_selected_rows_power_tariff p acc I P B i phase bill hi hp hb ic pc bc
  have exponent:3+max (localOverheadExponent-depthExponent p.depth) 0=(3:ℝ):=by
    norm_num [depth,depthExponent,localOverheadExponent]
  rw [exponent,show (p.n:ℝ)^(3:ℝ)=(p.n:ℝ)^3 by norm_num] at raw
  have coeff:0≤selectedRowOuterCoefficient I P B:=by
    have:=hi.trans (le_max_left I (2*P))
    unfold selectedRowOuterCoefficient mixedPhaseOuterCoefficient
    positivity
  have upper:p.delta≤1:=by have:=p.delta_half;linarith
  have padded:selectedRowOuterCoefficient I P B*(p.n:ℝ)^3*(p.L:ℝ)^12≤
      selectedRowOuterCoefficient I P B*((p.n:ℝ)+1)^3*(logBudget ((p.n:ℝ)/p.delta))^12:=by
    gcongr <;> first | exact level | linarith
  have final:=cubic_log_conversion (selectedRowOuterCoefficient I P B) 12 p.n p.delta
    coeff p.order p.delta_positive upper
  exact raw.trans (padded.trans (by simpa only [mul_assoc] using final))

theorem depth_one_mixed_with_selected_rows_parent_log (p : Parameters) (acc : accelerated p)
    (depth : p.depth=1) (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*((p.n:ℝ)^(1+localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12)
    (level : (p.L:ℝ)≤logBudget ((p.n:ℝ)/p.delta))
    (N : ℕ) (δ : ℝ) (N2 : 2≤N) (dom : p.n≤N) (reduced : p.n^1000≤N^947)
    (tol : p.delta=δ/64) (positive : 0<δ) (small : δ≤1) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      mainLogCoefficient (selectedRowOuterCoefficient I P B*7^12) 12*((N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12) := by
  have raw:=accelerated_mixed_with_selected_rows_power_tariff p acc I P B i phase bill hi hp hb ic pc bc
  have mag:=depth_one_mixed_power_parent p.n N (by omega) reduced
  rw [depth] at raw
  have logcap:(p.L:ℝ)≤7*logBudget ((N:ℝ)/δ):=by
    rw [tol] at level
    exact level.trans (shifted_child_log_budget p.n N N2 (by have:=p.order;omega) dom δ positive small)
  have coeff:0≤selectedRowOuterCoefficient I P B:=by
    have:=hi.trans (le_max_left I (2*P))
    unfold selectedRowOuterCoefficient mixedPhaseOuterCoefficient
    positivity
  have up:selectedRowOuterCoefficient I P B*(p.n:ℝ)^(3+max (localOverheadExponent-depthExponent 1) 0)*(p.L:ℝ)^12≤
      selectedRowOuterCoefficient I P B*(N:ℝ)^3*(7*logBudget ((N:ℝ)/δ))^12:=by gcongr
  have padded:selectedRowOuterCoefficient I P B*(N:ℝ)^3*(7*logBudget ((N:ℝ)/δ))^12≤
      (selectedRowOuterCoefficient I P B*7^12)*((N:ℝ)+1)^3*(logBudget ((N:ℝ)/δ))^12:=by
    rw [mul_pow]
    calc
      _ =(selectedRowOuterCoefficient I P B*7^12)*(N:ℝ)^3*(logBudget ((N:ℝ)/δ))^12:=by ring
      _ ≤_:=by gcongr;linarith
  have final:=cubic_log_conversion (selectedRowOuterCoefficient I P B*7^12) 12 N δ
    (by positivity) N2 positive small
  simpa only [depth] using raw.trans (up.trans (padded.trans (by simpa only [mul_assoc] using final)))

#print axioms rate_by_gain_phase_addition
#print axioms selected_row_outer_surcharge
#print axioms mixed_scalar_with_selected_rows_power_tariff
#print axioms accelerated_mixed_with_selected_rows_power_tariff
#print axioms depth_zero_mixed_with_selected_rows_main_log
#print axioms depth_one_mixed_with_selected_rows_parent_log
end NLARootBatch.MixedReference
end
