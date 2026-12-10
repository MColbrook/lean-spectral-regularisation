module

public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientQualityWork

@[expose] public section

/-! One additional dyadic bit makes the manuscript residual strict. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryStrictResidual
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLABalancedRecoveryQuotientPerturbation NLABalancedRecoveryQuotientQuality
  NLABalancedRecoveryResidualBudget NLABrentKungTraceFunctional
open scoped BigOperators

theorem source_residual_headroom (bits m : ℕ) :
    (2:ℝ)^(3*m+4)*((2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) ≤ (1/2:ℝ)^(bits+4) := by
  calc
    (2:ℝ)^(3*m+4)*(2^(4*m)*(1/2:ℝ)^(bits+20*m+20))=
        (2^(3*m+4)*2^(4*m))*(1/2:ℝ)^(bits+20*m+20) := by ring
    _=2^(7*m+4)*(1/2:ℝ)^(bits+20*m+20) := by rw [←pow_add,show (3*m+4)+4*m=7*m+4 by omega]
    _ ≤ (1/2:ℝ)^(bits+4) := NLABalancedRecoveryErrorBudget.half_headroom _ _ _ (by omega)

theorem quotient_residual_headroom (bits m k n : ℕ) (hSize : k+n=m)
    (a : Fin k→ℂ) (b : Fin n→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k)
    (hError : coeffNorm (q-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) :
    coeffNorm (rootPolynomial a*rootPolynomial b-q*((rootPolynomial a*rootPolynomial b) /ₘ q)) ≤
      (1/2:ℝ)^(bits+4) := by
  let e:ℝ:=(2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)
  have he : 0 ≤ e := by dsimp [e];positivity
  have hF0 : coeffNorm (rootPolynomial a) ≤ (2:ℝ)^k := by
    simpa only [rootPolynomial] using rootProduct_bound a ha
  have hG0 : coeffNorm (rootPolynomial b) ≤ (2:ℝ)^n := by
    simpa only [rootPolynomial] using rootProduct_bound b hb
  have hF : coeffNorm (rootPolynomial a) ≤ (2:ℝ)^m := hF0.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hG : coeffNorm (rootPolynomial b) ≤ (2:ℝ)^m := hG0.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hQ:=quotient_error_budget bits m k n hSize a b ha hb q hq hqd hError
  exact (product_residual_bound (rootPolynomial a) (rootPolynomial b) q
    ((rootPolynomial a*rootPolynomial b) /ₘ q) e (2^(2*m+1)*e) (2^m) (2^m)
    he (by positivity) (by positivity) (by positivity) hF hG hError hQ).trans
    ((residual_polynomial_bound m e he (factor_error_le_one bits m)).trans (source_residual_headroom bits m))

theorem actual_quotient_pair_quality (bits m k n : ℕ) (hSize : k+n=m)
    (a : Fin k→ℂ) (b : Fin n→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k)
    (hError : coeffNorm (q-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) :
    let Q:=(rootPolynomial a*rootPolynomial b) /ₘ q
    Q.Monic ∧ Q.natDegree=n ∧ (∀ z,q.IsRoot z → ‖z‖<2) ∧
      (∀ z,Q.IsRoot z → ‖z‖<2) ∧
      coeffNorm (rootPolynomial a*rootPolynomial b-q*Q)<(1/2:ℝ)^(bits+3) := by
  refine ⟨(quotient_monic_degree a b q hq hqd).1,(quotient_monic_degree a b q hq hqd).2,?_,?_,?_⟩
  · intro z hz
    apply perturbed_root_norm_lt_two a ha q (le_of_eq hqd) _ z hz
    change coeffNorm (rootPolynomial a-q)*2^k<1
    rw [←neg_sub q (rootPolynomial a),coeffNorm_neg]
    exact (mul_le_mul_of_nonneg_right hError (by positivity)).trans_lt (factor_radius_margin bits m k (by omega))
  · intro z hz
    exact quotient_root_norm bits m k n hSize a b ha hb q hq hqd hError z hz
  · apply (quotient_residual_headroom bits m k n hSize a b ha hb q hq hqd hError).trans_lt
    rw [show bits+4=(bits+3)+1 by omega,pow_succ]
    nlinarith only [show (0:ℝ)<(1/2:ℝ)^(bits+3) by positivity]

end NLABalancedRecoveryStrictResidual
end
