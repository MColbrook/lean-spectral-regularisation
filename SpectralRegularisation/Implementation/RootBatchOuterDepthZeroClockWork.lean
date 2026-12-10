module

public import SpectralRegularisation.Implementation.RootBatchOuterScalarPhaseBoundsWork
public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootGlobalExponentBudget NLARootCubicMainLogRate

def individualOuterCoefficient (a : ℝ) : ℝ := 4*a+8

theorem individual_outer_coefficient_positive (a : ℝ) (ha : 0≤a) :
    0 < individualOuterCoefficient a := by
  unfold individualOuterCoefficient
  positivity

theorem actual_individual_bill_outer_bound (a : ℝ) (ha : 0≤a) (p : Parameters) :
    a*((p.n:ℝ)+1)^2*(p.L:ℝ)^11+8≤
      individualOuterCoefficient a*(p.n:ℝ)^2*(p.L:ℝ)^11 := by
  have N:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have H:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have sq:((p.n:ℝ)+1)^2≤4*(p.n:ℝ)^2:=by nlinarith only [N]
  have unit:(1:ℝ)≤(p.n:ℝ)^2*(p.L:ℝ)^11:=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ N) (one_le_pow₀ H)
  have scaled:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq ha)
    (show (0:ℝ)≤(p.L:ℝ)^11 by positivity)
  unfold individualOuterCoefficient
  nlinarith only [scaled,unit]

/-- Depth zero has no power loss: 545/576 is strictly below 947/1000.
This charges the actual alternating controller to the original cubic log
rate, with constants selected independently of the input parameters. -/
theorem depth_zero_mixed_scalar_main_log (p : Parameters) (acc : accelerated p)
    (depth : p.depth=0) (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*(p.n:ℝ)^(1+localOverheadExponent)*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12)
    (level : (p.L:ℝ)≤logBudget ((p.n:ℝ)/p.delta)) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      mainLogCoefficient (mixedPhaseOuterCoefficient I P B) 12*((p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12) := by
  have raw:=accelerated_mixed_phase_power_tariff p acc I P B i phase bill hi hp hb ic pc bc
  have exponent:3+max (localOverheadExponent-depthExponent p.depth) 0=(3:ℝ):=by
    norm_num [depth,depthExponent,localOverheadExponent]
  rw [exponent,show (p.n:ℝ)^(3:ℝ)=(p.n:ℝ)^3 by norm_num] at raw
  have coeff:0≤mixedPhaseOuterCoefficient I P B:=by
    have:=hi.trans (le_max_left I (2*P))
    unfold mixedPhaseOuterCoefficient
    positivity
  have upper:p.delta≤1:=by have:=p.delta_half;linarith
  have padded:mixedPhaseOuterCoefficient I P B*(p.n:ℝ)^3*(p.L:ℝ)^12≤
      mixedPhaseOuterCoefficient I P B*((p.n:ℝ)+1)^3*(logBudget ((p.n:ℝ)/p.delta))^12:=by
    gcongr <;> first | exact level | linarith
  have final:=cubic_log_conversion (mixedPhaseOuterCoefficient I P B) 12 p.n p.delta
    coeff p.order p.delta_positive upper
  exact raw.trans (padded.trans (by simpa only [mul_assoc] using final))
#print axioms individual_outer_coefficient_positive
#print axioms actual_individual_bill_outer_bound
#print axioms depth_zero_mixed_scalar_main_log
end NLARootBatch.MixedReference
end
