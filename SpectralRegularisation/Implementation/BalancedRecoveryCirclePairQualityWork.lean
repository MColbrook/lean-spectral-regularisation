module

public import SpectralRegularisation.Implementation.BalancedRecoveryCircleErrorWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStrictResidualWork
public import SpectralRegularisation.Implementation.FiniteRootProductSplitWork

@[expose] public section

/-! Finite multiplicity-preserving transport from the executed Laurent error
to the original-coordinate factor pair and its strict coefficient residual. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCirclePairQuality
open Polynomial NLAPolynomialCoefficientL1 NLABrentKungTraceFunctional
  NLABalancedRecoveryCircleProgram NLABalancedRecoveryCircleError
open scoped BigOperators

theorem circle_pair_quality (bits m k : ℕ) (hk : k<m) (roots : Fin m→ℂ)
    (hInside : ∀ i:Fin m,i.val<k → ‖roots i‖ ≤ 1) (row : ℂ[X])
    (hError : ∀ j<m,‖row.coeff j-∑ i:Fin m,if i.val<k then roots i^j else 0‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)))
    (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16)
    (hUnit : ∀ i,‖c+(r:ℂ)*roots i‖ ≤ 1) :
    let p:=rootPolynomial (fun i=>c+(r:ℂ)*roots i)
    let q:=innerModel k c r row
    let Q:=p /ₘ q
    q.Monic ∧ q.natDegree=k ∧ Q.Monic ∧ Q.natDegree=m-k ∧
      (∀ z,q.IsRoot z → ‖z‖<2) ∧ (∀ z,Q.IsRoot z → ‖z‖<2) ∧
      coeffNorm (p-q*Q)<(1/2:ℝ)^(bits+3) := by
  let a:Fin k→ℂ:=fun i=>roots (Fin.castLE (le_of_lt hk) i)
  let original:Fin m→ℂ:=fun i=>c+(r:ℂ)*roots i
  let first:Fin k→ℂ:=fun i=>original (Fin.castLE (le_of_lt hk) i)
  let last:Fin (m-k)→ℂ:=fun j=>original ⟨k+j.val,by omega⟩
  have ha : ∀ i,‖a i‖ ≤ 1 := by intro i;exact hInside _ i.isLt
  have hFirst : ∀ i,‖first i‖ ≤ 1 := by intro i;exact hUnit _
  have hLast : ∀ i,‖last i‖ ≤ 1 := by intro i;exact hUnit _
  have hTail:=prefix_tail_accuracy bits m k hk row roots hError
  have hErr:=innerModel_error bits m k (le_of_lt hk) a ha row hTail c r hc hr hr16
  have hErr' : coeffNorm (innerModel k c r row-rootPolynomial first) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20) := by
    exact hErr.trans (source_error_le_conservative_allowance bits m)
  have hq:=NLARootCircleNormalizationMath.normalizedCircle_monic_degree k (-c*(r⁻¹:ℝ)) r⁻¹
    (inv_ne_zero (ne_of_gt hr)) (NLABalancedRecoveryFiniteExpError.factorFromTail k row.divX)
    (NLABalancedRecoveryFactorAccuracy.factorFromTail_monic k row.divX)
    (NLABalancedRecoveryFactorAccuracy.factorFromTail_natDegree k row.divX)
  change (innerModel k c r row).Monic ∧ (innerModel k c r row).natDegree=k at hq
  have hProduct : rootPolynomial original=rootPolynomial first*rootPolynomial last := by
    exact NLAFiniteRootProductSplit.root_product_prefix_tail m k (le_of_lt hk) original
  have hQuality:=NLABalancedRecoveryStrictResidual.actual_quotient_pair_quality bits m k (m-k)
    (by omega) first last hFirst hLast (innerModel k c r row) hq.1 hq.2 hErr'
  refine ⟨hq.1,hq.2,?_⟩
  simpa only [←hProduct] using hQuality

end NLABalancedRecoveryCirclePairQuality
end
