module

public import SpectralRegularisation.Implementation.ScalarCauchyNumeratorAlgebraWork

@[expose] public section

/-! The rational values and derivatives used by the actual J/J' consumer.
Repeated poles and repeated queries are permitted; only each query's
disjointness from every pole is used for division. The weighted numerator
and product identities are attributed to ScalarCauchyNumeratorAlgebraWork
and Mathlib's Lagrange nodal polynomials. No execution is asserted here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyDerivativeAlgebra
open Polynomial NLAPolynomialInterpolationAlgebra NLAScalarCauchyNumeratorAlgebra
variable {K : Type*} [Field K]

def derivativeSum (m : ℕ) (points a b : ℕ → K) (z : K) : K :=
  -∑ i ∈ Finset.range m,a i*b i/(z-points i)^2

theorem numerator_wronskian (m : ℕ) (points a b : ℕ → K) :
    (numerator m points a b).derivative*pointProduct m points-
      numerator m points a b*(pointProduct m points).derivative=
    -∑ i ∈ Finset.range m,C (a i*b i)*(Lagrange.nodal ((Finset.range m).erase i) points)^2 := by
  classical
  simp only [numerator,weightedProduct,derivative_sum,derivative_mul,
    derivative_C,zero_mul,zero_add,Finset.sum_mul,←Finset.sum_sub_distrib,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hFactor : pointProduct m points=
      (X-C (points i))*Lagrange.nodal ((Finset.range m).erase i) points :=
    Lagrange.nodal_eq_mul_nodal_erase hi
  rw [hFactor,derivative_mul,derivative_X_sub_C]
  ring

theorem nodal_erase_eval (m : ℕ) (points : ℕ → K) (z : K)
    (hAway : ∀ i<m,z≠points i) (i : ℕ) (hi : i<m) :
    (Lagrange.nodal ((Finset.range m).erase i) points).eval z=
      (pointProduct m points).eval z/(z-points i) := by
  have hFactor : pointProduct m points=
      (X-C (points i))*Lagrange.nodal ((Finset.range m).erase i) points :=
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_range.mpr hi)
  apply (eq_div_iff (sub_ne_zero.mpr (hAway i hi))).2
  rw [hFactor,eval_mul,eval_sub,eval_X,eval_C]
  ring

theorem derivative_quotient (m : ℕ) (points a b : ℕ → K) (z : K)
    (hAway : ∀ i<m,z≠points i) :
    ((numerator m points a b).derivative.eval z*(pointProduct m points).eval z-
      (numerator m points a b).eval z*(pointProduct m points).derivative.eval z)/
        ((pointProduct m points).eval z)^2=derivativeSum m points a b z := by
  classical
  have hIdentity:=congrArg (fun p : K[X]=>p.eval z) (numerator_wronskian m points a b)
  simp only [eval_sub,eval_mul,eval_neg,eval_finsetSum,eval_C,eval_pow] at hIdentity
  rw [hIdentity,neg_div]
  unfold derivativeSum
  congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nodal_erase_eval m points z hAway i (Finset.mem_range.mp hi)]
  have hQ:=denominator_ne_zero m points z hAway
  have hzi:=sub_ne_zero.mpr (hAway i (Finset.mem_range.mp hi))
  field_simp

end NLALocalIterationCauchyDerivativeAlgebra
end
