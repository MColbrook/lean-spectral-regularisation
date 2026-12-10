module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfRoundExecutionWork

@[expose] public section

/-! Concrete near-linear raw-size clock for the whole applied half round.
All arithmetic/kernel counts are already executed, not supplied certificates. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfRoundRate
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialHalfGcdRawFrontRate

def halfRoundRateConstant (power : ℕ) : ℝ := rawRateConstant power+4*productBase power+694

theorem halfRoundRateConstant_positive (power : ℕ) : 0 < halfRoundRateConstant power := by
  have := rawRateConstant_positive power
  have := productBase_positive power
  unfold halfRoundRateConstant
  positivity

theorem extra_clock_bound (power P T : ℕ) (hPower : 0 < power) (hP : 0 < P) (hPT : P ≤ T) :
    ((4*NLAToomRootExecution.rootClock (2^power) P+250*P+444:ℕ):ℝ) ≤
      (4*productBase power+694)*(T:ℝ)^exponent power := by
  have exponentOne := exponent_ge_one power
  have pOne : 1 ≤ P := by omega
  have tOne : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have clock := rootClock_bound_all power P hPower
  rw [max_eq_right pOne] at clock
  have mono := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ P)
    (show (P:ℝ) ≤ T by exact_mod_cast hPT) (by linarith : 0 ≤ exponent power)
  have growth : (NLAToomRootExecution.rootClock (2^power) P:ℝ) ≤ productBase power*(T:ℝ)^exponent power :=
    clock.trans (mul_le_mul_of_nonneg_left mono (productBase_positive power).le)
  have linearT : (T:ℝ) ≤ (T:ℝ)^exponent power := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le tOne exponentOne
  have pT : (P:ℝ) ≤ T := by exact_mod_cast hPT
  have linearP : (P:ℝ) ≤ (T:ℝ)^exponent power := pT.trans linearT
  have unit := Real.one_le_rpow tOne (by linarith : 0 ≤ exponent power)
  push_cast
  linarith only [growth,linearP,unit]

end NLAPolynomialFullGcdHalfRoundRate
end
