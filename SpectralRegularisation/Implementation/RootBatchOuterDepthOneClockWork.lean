module

public import SpectralRegularisation.Implementation.RootBatchOuterDepthZeroClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootGlobalExponentBudget NLARootCubicMainLogRate

theorem first_child_dimension_rpow (n N : ℕ) (reduced : n^1000≤N^947) :
    (n:ℝ)≤(N:ℝ)^(947/1000:ℝ) := by
  have power:((N:ℝ)^(947/1000:ℝ))^1000=(N:ℝ)^947:=by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg n) (by positivity)
    (by decide : (1000:ℕ)≠0)).mp
  rw [power]
  exact_mod_cast reduced

/-- The actual first child-size inequality pays the complete depth-one
mixed-controller power, without changing either manuscript exponent. -/
theorem depth_one_mixed_power_parent (n N : ℕ) (N1 : 1≤N) (reduced : n^1000≤N^947) :
    (n:ℝ)^(3+max (localOverheadExponent-depthExponent 1) 0)≤(N:ℝ)^3 := by
  have base:(1:ℝ)≤N:=by exact_mod_cast N1
  have positive:(0:ℝ)<N:=by linarith
  have e0:(0:ℝ)≤3+max (localOverheadExponent-depthExponent 1) 0:=by
    norm_num [localOverheadExponent,depthExponent]
  have exponent:(947/1000:ℝ)*(3+max (localOverheadExponent-depthExponent 1) 0)≤3:=by
    norm_num [localOverheadExponent,depthExponent]
  calc
    _ ≤((N:ℝ)^(947/1000:ℝ))^(3+max (localOverheadExponent-depthExponent 1) 0):=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (first_child_dimension_rpow n N reduced) e0
    _ =(N:ℝ)^((947/1000:ℝ)*(3+max (localOverheadExponent-depthExponent 1) 0)):=by
      rw [←Real.rpow_mul positive.le]
    _ ≤(N:ℝ)^(3:ℝ):=Real.rpow_le_rpow_of_exponent_le base exponent
    _ =_:=by norm_num

theorem shifted_child_log_budget (n N : ℕ) (N2 : 2≤N) (n1 : 1≤n) (dom : n≤N)
    (δ : ℝ) (positive : 0<δ) (small : δ≤1) :
    logBudget ((n:ℝ)/(δ/64))≤7*logBudget ((N:ℝ)/δ) := by
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have nr:(n:ℝ)≤N:=by exact_mod_cast dom
  have two:0<Real.log 2:=Real.log_pos (by norm_num)
  have cmp:=Real.log_le_log (div_pos np positive) (div_le_div_of_nonneg_right nr positive.le)
  have parent:0≤Real.log ((N:ℝ)/δ):=Real.log_nonneg
    ((by norm_num : (1:ℝ)≤2).trans (ratio_ge_two N δ N2 positive small))
  have frac:=div_le_div_of_nonneg_right cmp two.le
  have eq:Real.log ((n:ℝ)/(δ/64))=6*Real.log 2+Real.log ((n:ℝ)/δ):=by
    rw [show (n:ℝ)/(δ/64)=(2:ℝ)^6*((n:ℝ)/δ) by ring,
      Real.log_mul (by norm_num) (div_ne_zero np.ne' positive.ne'),Real.log_pow]
    norm_num
  have budget:logBudget ((n:ℝ)/(δ/64))=13+Real.log ((n:ℝ)/δ)/Real.log 2:=by
    unfold logBudget
    rw [eq]
    field_simp
    <;>ring
  have non:0≤Real.log ((N:ℝ)/δ)/Real.log 2:=div_nonneg parent two.le
  rw [budget]
  unfold logBudget
  linarith only [frac,non]

/-- The same original depth-one run is charged at every compatible parent;
the parent order and tolerance are proof parameters, never program inputs. -/
theorem depth_one_mixed_scalar_parent_log (p : Parameters) (acc : accelerated p)
    (depth : p.depth=1) (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*(p.n:ℝ)^(1+localOverheadExponent)*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12)
    (level : (p.L:ℝ)≤logBudget ((p.n:ℝ)/p.delta))
    (N : ℕ) (δ : ℝ) (N2 : 2≤N) (dom : p.n≤N) (reduced : p.n^1000≤N^947)
    (tol : p.delta=δ/64) (positive : 0<δ) (small : δ≤1) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      mainLogCoefficient (mixedPhaseOuterCoefficient I P B*7^12) 12*((N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12) := by
  have raw:=accelerated_mixed_phase_power_tariff p acc I P B i phase bill hi hp hb ic pc bc
  have mag:=depth_one_mixed_power_parent p.n N (by omega) reduced
  rw [depth] at raw
  have logcap:(p.L:ℝ)≤7*logBudget ((N:ℝ)/δ):=by
    rw [tol] at level
    exact level.trans (shifted_child_log_budget p.n N N2 (by have:=p.order;omega) dom δ positive small)
  have coeff:0≤mixedPhaseOuterCoefficient I P B:=by
    have:=hi.trans (le_max_left I (2*P))
    unfold mixedPhaseOuterCoefficient
    positivity
  have up:mixedPhaseOuterCoefficient I P B*(p.n:ℝ)^(3+max (localOverheadExponent-depthExponent 1) 0)*(p.L:ℝ)^12≤
      mixedPhaseOuterCoefficient I P B*(N:ℝ)^3*(7*logBudget ((N:ℝ)/δ))^12:=by gcongr
  have padded:mixedPhaseOuterCoefficient I P B*(N:ℝ)^3*(7*logBudget ((N:ℝ)/δ))^12≤
      (mixedPhaseOuterCoefficient I P B*7^12)*((N:ℝ)+1)^3*(logBudget ((N:ℝ)/δ))^12:=by
    rw [mul_pow]
    calc
      _ =(mixedPhaseOuterCoefficient I P B*7^12)*(N:ℝ)^3*(logBudget ((N:ℝ)/δ))^12:=by ring
      _ ≤_:=by gcongr;linarith
  have final:=cubic_log_conversion (mixedPhaseOuterCoefficient I P B*7^12) 12 N δ
    (by positivity) N2 positive small
  simpa only [depth] using raw.trans (up.trans (padded.trans (by simpa only [mul_assoc] using final)))
#print axioms first_child_dimension_rpow
#print axioms depth_one_mixed_power_parent
#print axioms shifted_child_log_budget
#print axioms depth_one_mixed_scalar_parent_log
end NLARootBatch.MixedReference
end
