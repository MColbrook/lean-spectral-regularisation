module

public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientPerturbationWork
public import SpectralRegularisation.Implementation.BalancedRecoveryResidualBudgetWork

@[expose] public section

/-! The actual monic quotient has the required residual and root-radius bound.
All roots below are ghost occurrences; no inverse or quotient is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryQuotientQuality
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLABalancedRecoveryQuotientPerturbation NLABalancedRecoveryResidualBudget
  NLABrentKungTraceFunctional
open scoped BigOperators

theorem quotient_monic_degree {k n : ℕ} (a : Fin k→ℂ) (b : Fin n→ℂ)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k) :
    ((rootPolynomial a*rootPolynomial b) /ₘ q).Monic ∧
      ((rootPolynomial a*rootPolynomial b) /ₘ q).natDegree=n := by
  have hp := (rootPolynomial_monic a).mul (rootPolynomial_monic b)
  have hpd : (rootPolynomial a*rootPolynomial b).natDegree=k+n := by
    rw [natDegree_mul (rootPolynomial_monic a).ne_zero (rootPolynomial_monic b).ne_zero,
      rootPolynomial_natDegree,rootPolynomial_natDegree]
  constructor
  · change ((rootPolynomial a*rootPolynomial b) /ₘ q).leadingCoeff=1
    rw [leadingCoeff_divByMonic_of_monic hq, hp.leadingCoeff]
    rw [degree_eq_natDegree hq.ne_zero,degree_eq_natDegree hp.ne_zero,hqd,hpd]
    exact_mod_cast (show k ≤ k+n by omega)
  · rw [natDegree_divByMonic _ hq,hpd,hqd]
    omega

theorem quotient_error_budget (bits m k n : ℕ) (hSize : k+n=m)
    (a : Fin k→ℂ) (b : Fin n→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k)
    (hError : coeffNorm (q-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) :
    coeffNorm ((rootPolynomial a*rootPolynomial b) /ₘ q-rootPolynomial b) ≤
      (2:ℝ)^(2*m+1)*((2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) := by
  let e:ℝ:=(2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)
  have he : 0 ≤ e := by dsimp [e];positivity
  have hs : e*2^(n+k) ≤ 1/2 := by
    rw [show n+k=m by omega]
    exact factor_error_small bits m
  exact (actual_quotient_error a b ha hb q hq hqd e he hError hs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : 2*n+k+1 ≤ 2*m+1)) he)

theorem quotient_root_norm (bits m k n : ℕ) (hSize : k+n=m)
    (a : Fin k→ℂ) (b : Fin n→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k)
    (hError : coeffNorm (q-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20))
    (z : ℂ) (hz : ((rootPolynomial a*rootPolynomial b) /ₘ q).IsRoot z) : ‖z‖<2 := by
  have hQ:=quotient_error_budget bits m k n hSize a b ha hb q hq hqd hError
  have hMargin : coeffNorm (rootPolynomial b-(rootPolynomial a*rootPolynomial b) /ₘ q)*2^n<1 := by
    rw [←neg_sub ((rootPolynomial a*rootPolynomial b) /ₘ q) (rootPolynomial b),coeffNorm_neg]
    exact (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_lt
      (quotient_radius_margin bits m n (by omega))
  exact perturbed_root_norm_lt_two b hb _ (le_of_eq (quotient_monic_degree a b q hq hqd).2)
    hMargin z hz

theorem quotient_product_residual (bits m k n : ℕ) (hSize : k+n=m)
    (a : Fin k→ℂ) (b : Fin n→ℂ) (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqd : q.natDegree=k)
    (hError : coeffNorm (q-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)) :
    coeffNorm (rootPolynomial a*rootPolynomial b-q*((rootPolynomial a*rootPolynomial b) /ₘ q)) ≤
      (1/2:ℝ)^(bits+3) := by
  let e:ℝ:=(2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20)
  have he : 0 ≤ e := by dsimp [e];positivity
  have hF0 : coeffNorm (rootPolynomial a) ≤ (2:ℝ)^k := by
    simpa only [rootPolynomial] using rootProduct_bound a ha
  have hG0 : coeffNorm (rootPolynomial b) ≤ (2:ℝ)^n := by
    simpa only [rootPolynomial] using rootProduct_bound b hb
  have hF : coeffNorm (rootPolynomial a) ≤ (2:ℝ)^m :=
    hF0.trans (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ m))
  have hG : coeffNorm (rootPolynomial b) ≤ (2:ℝ)^m :=
    hG0.trans (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ m))
  have hQ:=quotient_error_budget bits m k n hSize a b ha hb q hq hqd hError
  have h:=product_residual_bound (rootPolynomial a) (rootPolynomial b) q
    ((rootPolynomial a*rootPolynomial b) /ₘ q) e (2^(2*m+1)*e) (2^m) (2^m)
    he (by positivity) (by positivity) (by positivity) hF hG hError hQ
  exact h.trans ((residual_polynomial_bound m e he (factor_error_le_one bits m)).trans
    (source_residual_budget bits m))

end NLABalancedRecoveryQuotientQuality
end
