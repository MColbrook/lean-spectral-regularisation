module

public import SpectralRegularisation.Implementation.BalancedRecoveryFiniteExpErrorWork
public import SpectralRegularisation.Implementation.BalancedRecoveryErrorBudgetWork
public import SpectralRegularisation.Implementation.FactorAffineIdentityWork

@[expose] public section

/-! Source coefficient-error precision for the finite recovered factor.
This is mathematics; physical integration/exp/reversal remains a charged client. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorAccuracy
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLAFactorAffineIdentity NLABalancedRecoveryFiniteExpError
  NLABalancedRecoveryErrorBudget NLAPolynomialPrefixIntegral NLAFormalLogExp
open scoped BigOperators

theorem factorFromTail_coeff_top (k : ℕ) (tail : ℂ[X]) :
    (factorFromTail k tail).coeff k=1 := by
  unfold factorFromTail
  rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,PowerSeries.coeff_trunc]
  rw [if_pos (by omega : 0<k+1)]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply constantCoeff_expOf
  rw [map_neg,Polynomial.constantCoeff_coe,NLAPolynomialPrefixIntegral.coeff_zero,neg_zero]

theorem factorFromTail_monic (k : ℕ) (tail : ℂ[X]) :
    (factorFromTail k tail).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one k (factorFromTail_natDegree_le k tail)
    (factorFromTail_coeff_top k tail)

theorem factorFromTail_natDegree (k : ℕ) (tail : ℂ[X]) :
    (factorFromTail k tail).natDegree=k := by
  apply le_antisymm (factorFromTail_natDegree_le k tail)
  exact le_natDegree_of_ne_zero (by rw [factorFromTail_coeff_top];exact one_ne_zero)

theorem affine_recovered_factor_error (b m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (tail : ℂ[X])
    (hError : ∀ i<k,‖tail.coeff i-∑ j,a j^(i+1)‖ ≤
      (1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)))
    (c r : ℂ) (hc : ‖c‖ ≤ 16) (hr : ‖r‖ ≤ 16) :
    coeffNorm (affineBack k c r (factorFromTail k tail)-affineBack k c r (∏ i,(X-C (a i)))) ≤
      (1/2:ℝ)^(b+20*m+20) := by
  have hs : (k+1:ℝ)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) ≤ 1/2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using log_error_small b m k hk
  have h:=affine_factorFromTail_error a ha tail _ (by positivity) hs hError c r hc hr
  exact h.trans (by simpa only [Nat.cast_add,Nat.cast_one] using affine_coefficient_error_budget b m k hk)

theorem affine_recovered_factor_root_norm (b m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (tail : ℂ[X])
    (hError : ∀ i<k,‖tail.coeff i-∑ j,a j^(i+1)‖ ≤
      (1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)))
    (c r : ℂ) (hc : ‖c‖ ≤ 16) (hr : ‖r‖ ≤ 16) (hr0 : r≠0)
    (hUnit : ∀ i,‖c+r*a i‖ ≤ 1) (z : ℂ)
    (hz : (affineBack k c r (factorFromTail k tail)).IsRoot z) : ‖z‖<2 := by
  have he:=affine_recovered_factor_error b m k hk a ha tail hError c r hc hr
  rw [affineBack_rootProduct a c r hr0] at he
  have hSmall : coeffNorm ((∏ i,(X-C (c+r*a i)))-affineBack k c r (factorFromTail k tail))*2^k<1 := by
    rw [←neg_sub (affineBack k c r (factorFromTail k tail)) (∏ i,(X-C (c+r*a i))),coeffNorm_neg]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_lt
      (coefficient_error_radius_two_margin b m k hk)
  exact perturbed_root_norm_lt_two (fun i=>c+r*a i) hUnit _
    (affineBack_natDegree_le k c r _) hSmall z hz

end NLABalancedRecoveryFactorAccuracy
end
