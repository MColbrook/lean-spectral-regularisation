module

public import SpectralRegularisation.Implementation.FactorCoefficientGeometryWork
public import SpectralRegularisation.Implementation.FiniteExpCoefficientMajorantWork
public import SpectralRegularisation.Implementation.BrentKungTraceIntegralAlgebraWork

@[expose] public section

/-! Finite propagation of power-sum error through negative integration,
formal exponential, padded reversal and the affine return to original variables.
Root lists occur only in mathematical specifications. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFiniteExpError
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLAFiniteExpCoefficientMajorant NLAPolynomialPrefixIntegral
  NLABrentKungTraceFunctional NLABrentKungTraceExponentialAlgebra
  NLABrentKungTraceIntegralAlgebra NLAFormalLogExp
open scoped BigOperators

theorem integral_natDegree_le (k : ℕ) (p : ℂ[X]) :
    (integratePrefix k p).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  cases i with
  | zero => omega
  | succ i => rw [coeff_succ];simp [show ¬i<k by omega]

theorem negative_integral_zero (k : ℕ) (p : ℂ[X]) :
    (-integratePrefix k p).coeff 0=0 := by simp [NLAPolynomialPrefixIntegral.coeff_zero]

theorem negative_integral_error (k : ℕ) (p q : ℂ[X]) (e : ℝ)
    (he : 0 ≤ e) (hError : ∀ i<k,‖p.coeff i-q.coeff i‖ ≤ e) :
    coeffNorm ((-integratePrefix k p)-(-integratePrefix k q)) ≤ (k+1)*e := by
  have hCast : ((k+1:ℕ):ℝ)=(k:ℝ)+1 := by simp
  rw [←hCast]
  apply coeffNorm_le_count_mul _ (k+1) e
  · have hp : (-integratePrefix k p).natDegree ≤ k := by
      simpa only [natDegree_neg] using integral_natDegree_le k p
    have hq : (-integratePrefix k q).natDegree ≤ k := by
      simpa only [natDegree_neg] using integral_natDegree_le k q
    exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le hp hq)) (by omega)
  · intro j hj
    cases j with
    | zero => simpa [NLAPolynomialPrefixIntegral.coeff_zero] using he
    | succ i =>
      have hik : i<k := by omega
      have hd : (1:ℝ) ≤ ‖((i+1:ℕ):ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
      have heq : (((-integratePrefix k p)-(-integratePrefix k q)).coeff (i+1))=
          -((p.coeff i-q.coeff i)/((i+1:ℕ):ℂ)) := by
        simp only [coeff_sub,coeff_neg,coeff_succ,if_pos hik]
        ring
      rw [heq,norm_neg,norm_div]
      apply (div_le_iff₀ (by linarith : 0<‖((i+1:ℕ):ℂ)‖)).mpr
      exact (hError i hik).trans (le_mul_of_one_le_right he hd)

theorem reciprocal_norm_le {k : ℕ} (a : Fin k→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) :
    coeffNorm (reciprocalPolynomial a) ≤ 2^k := by
  simpa only [reciprocalPolynomial,Polynomial.reverse,coeffNorm_reflect,rootPolynomial]
    using rootProduct_bound a ha

def factorFromTail (k : ℕ) (tail : ℂ[X]) : ℂ[X] :=
  Polynomial.reflect k (PowerSeries.trunc (k+1)
    (expOf ((-integratePrefix k tail):PowerSeries ℂ)))

theorem factorFromTail_natDegree_le (k : ℕ) (tail : ℂ[X]) :
    (factorFromTail k tail).natDegree ≤ k := by
  apply natDegree_reflect_le.trans
  exact max_le le_rfl (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ k))

theorem factorFromTail_error {k : ℕ} (a : Fin k→ℂ) (ha : ∀ i,‖a i‖ ≤ 1)
    (tail : ℂ[X]) (e : ℝ) (he : 0 ≤ e) (hSmall : (k+1)*e ≤ 1/2)
    (hError : ∀ i<k,‖tail.coeff i-(traceTail k (rootPolynomial a) X).coeff i‖ ≤ e) :
    coeffNorm (factorFromTail k tail-rootPolynomial a) ≤ 2^(k+1)*(k+1)*e := by
  have hTarget:=finite_exp_tracePrefix a (X:ℂ[X])
  simp only [eval_X] at hTarget
  have hDiff : coeffNorm ((-integratePrefix k tail)-tracePrefix k (rootPolynomial a) X) ≤ (k+1)*e := by
    rw [tracePrefix_eq_negative_integral]
    exact negative_integral_error k tail _ e he hError
  have hBound:=exp_trunc_perturbation k (tracePrefix k (rootPolynomial a) X)
    (-integratePrefix k tail) (reciprocalPolynomial a)
    (tracePrefix_constant _ _ _) (negative_integral_zero k tail) hTarget (hDiff.trans hSmall)
  unfold factorFromTail
  rw [←reciprocalPolynomial_reflect a,←reflect_sub,coeffNorm_reflect]
  calc
    coeffNorm (PowerSeries.trunc (k+1) (expOf ((-integratePrefix k tail):PowerSeries ℂ))-
        reciprocalPolynomial a) ≤
        2*coeffNorm (reciprocalPolynomial a)*
          coeffNorm ((-integratePrefix k tail)-tracePrefix k (rootPolynomial a) X) := by simpa only [Polynomial.coe_neg] using hBound
    _ ≤ 2*2^k*((k+1)*e) := mul_le_mul
      (mul_le_mul_of_nonneg_left (reciprocal_norm_le a ha) (by norm_num)) hDiff
      (coeffNorm_nonneg _) (by positivity)
    _=2^(k+1)*(k+1)*e := by rw [pow_succ];ring

theorem traceTail_X_coeff {k : ℕ} (a : Fin k→ℂ) (i : ℕ) (hi : i<k) :
    (traceTail k (rootPolynomial a) X).coeff i=∑ j,a j^(i+1) := by
  rw [traceTail_coeff _ _ _ _ hi,traceFunctional_rootPolynomial]
  simp only [eval_pow,eval_X]

theorem factorFromTail_error_of_power_sums {k : ℕ} (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (tail : ℂ[X]) (e : ℝ) (he : 0 ≤ e)
    (hSmall : (k+1)*e ≤ 1/2)
    (hError : ∀ i<k,‖tail.coeff i-∑ j,a j^(i+1)‖ ≤ e) :
    coeffNorm (factorFromTail k tail-rootPolynomial a) ≤ 2^(k+1)*(k+1)*e := by
  apply factorFromTail_error a ha tail e he hSmall
  intro i hi
  simpa only [traceTail_X_coeff a i hi] using hError i hi

theorem affine_factorFromTail_error {k : ℕ} (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (tail : ℂ[X]) (e : ℝ) (he : 0 ≤ e)
    (hSmall : (k+1)*e ≤ 1/2)
    (hError : ∀ i<k,‖tail.coeff i-∑ j,a j^(i+1)‖ ≤ e)
    (c r : ℂ) (hc : ‖c‖ ≤ 16) (hr : ‖r‖ ≤ 16) :
    coeffNorm (affineBack k c r (factorFromTail k tail)-affineBack k c r (rootPolynomial a)) ≤
      32^k*2^(k+1)*(k+1)*e := by
  calc
    coeffNorm (affineBack k c r (factorFromTail k tail)-affineBack k c r (rootPolynomial a)) ≤
        32^k*coeffNorm (factorFromTail k tail-rootPolynomial a) :=
      affineBack_error_le k c r _ _ (factorFromTail_natDegree_le k tail)
        (rootProduct_natDegree_le a) hc hr
    _ ≤ 32^k*(2^(k+1)*(k+1)*e) := mul_le_mul_of_nonneg_left
      (factorFromTail_error_of_power_sums a ha tail e he hSmall hError) (by positivity)
    _=32^k*2^(k+1)*(k+1)*e := by ring

end NLABalancedRecoveryFiniteExpError
end
