module

public import SpectralRegularisation.Implementation.DerivativeLocalSeriesBoundsWork
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! AI local algebra: the formal inverse-product coefficient really vanishes
when the chosen root factors divide the source polynomial. This does not yet
establish the derivative-root magnitude contradiction. -/
noncomputable section
namespace NLADerivativeLocalQuotient
open scoped BigOperators
open NLADerivativeLocalSeriesBounds

theorem reverse_linear (a : ℂ) :
    (Polynomial.X-Polynomial.C a).reverse=1-Polynomial.C a*Polynomial.X := by
  simp [Polynomial.reverse, Polynomial.reflect_sub]

theorem reverse_product_linear {ι : Type*} (S : Finset ι) (a : ι → ℂ) :
    (((∏ i ∈ S, (Polynomial.X-Polynomial.C (a i)) : Polynomial ℂ).reverse) : PowerSeries ℂ)=
      ∏ i ∈ S, (1-PowerSeries.C (a i)*PowerSeries.X) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Polynomial.reverse]
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.reverse_mul_of_domain,
      Polynomial.coe_mul, reverse_linear, ih]
    simp

theorem reversed_quotient_identity (p q s : Polynomial ℂ)
    (hFactor : p=q*s) (hMonic : q.Monic) :
    (p.reverse : PowerSeries ℂ)*(q.reverse : PowerSeries ℂ)⁻¹=(s.reverse : PowerSeries ℂ) := by
  have hunit : PowerSeries.constantCoeff (q.reverse : PowerSeries ℂ) ≠ 0 := by
    simpa only [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse,
      hMonic.leadingCoeff] using (one_ne_zero : (1:ℂ)≠0)
  rw [hFactor, Polynomial.reverse_mul_of_domain, Polynomial.coe_mul]
  calc
    (q.reverse : PowerSeries ℂ)*(s.reverse : PowerSeries ℂ)*(q.reverse : PowerSeries ℂ)⁻¹
        =(s.reverse : PowerSeries ℂ)*((q.reverse : PowerSeries ℂ)*(q.reverse : PowerSeries ℂ)⁻¹) := by ring
    _ = (s.reverse : PowerSeries ℂ) := by rw [PowerSeries.mul_inv_cancel _ hunit, mul_one]

theorem reversed_quotient_coefficient_zero (p q s : Polynomial ℂ)
    (hFactor : p=q*s) (hMonic : q.Monic) (d : ℕ) (hDegree : s.natDegree<d) :
    PowerSeries.coeff d ((p.reverse : PowerSeries ℂ)*(q.reverse : PowerSeries ℂ)⁻¹)=0 := by
  rw [reversed_quotient_identity p q s hFactor hMonic, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.reverse_natDegree_le s).trans_lt hDegree)


theorem product_linear_monic {ι : Type*} (S : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ S, (Polynomial.X-Polynomial.C (a i))).Monic := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Polynomial.monic_one : (1:Polynomial ℂ).Monic)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (Polynomial.monic_X_sub_C (a i)).mul ih

theorem local_coefficient_cancellation (l d : ℕ) (a : Fin (l+1) → ℂ)
    (p s : Polynomial ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hDegree : p.natDegree=l+d) (hQuotientDegree : s.natDegree<d) :
    ∑ r ∈ Finset.range (d+1), p.coeff (l+r)*PowerSeries.coeff r (∏ i, geometric (a i))=0 := by
  have hz := reversed_quotient_coefficient_zero p _ s hFactor
    (product_linear_monic Finset.univ a) d hQuotientDegree
  rw [reverse_product_linear, ← prod_geometric_eq_actual_inverse] at hz
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrd : r ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, hDegree,
    Polynomial.revAt_le (by omega)]
  have hindex : l+d-(d-r)=l+r := by omega
  rw [hindex, mul_comm]

end NLADerivativeLocalQuotient
end
