module

public import SpectralRegularisation.Implementation.PolynomialInterpolationAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAScalarCauchyNumeratorAlgebra
open Polynomial NLAPolynomialInterpolationAlgebra
variable {K : Type*} [Field K]

def numerator (m : ℕ) (points a b : ℕ → K) : K[X] :=
  weightedProduct (Finset.range m) points (fun i => a i*b i)

def interpolationValues (m : ℕ) (points a b : ℕ → K) (i : ℕ) : K :=
  a i*b i*(pointProduct m points).derivative.eval (points i)

def cauchySum (m : ℕ) (points a b : ℕ → K) (z : K) : K :=
  ∑ i ∈ Finset.range m, a i*b i/(z-points i)

theorem nodeWeight_values (m : ℕ) (points a b : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) (i : ℕ) (hi : i<m) :
    nodeWeight m points (interpolationValues m points a b) i=a i*b i := by
  unfold nodeWeight interpolationValues
  exact mul_div_cancel_right₀ _ (derivative_eval_ne_zero m points hDistinct i hi)

theorem interpolate_values (m : ℕ) (points a b : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) :
    interpolant m points (interpolationValues m points a b)=numerator m points a b := by
  rw [interpolant_eq_weightedProduct]
  unfold numerator weightedProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [nodeWeight_values m points a b hDistinct i (Finset.mem_range.mp hi)]

theorem numerator_degree (m : ℕ) (points a b : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) :
    (numerator m points a b).degree<(m:WithBot ℕ) := by
  rw [←interpolate_values m points a b hDistinct]
  exact interpolant_degree m points _ hDistinct

theorem numerator_eq_sum_quotients (m : ℕ) (points a b : ℕ → K) :
    numerator m points a b=
      ∑ i ∈ Finset.range m, C (a i*b i)*(pointProduct m points/(X-C (points i))) := by
  unfold numerator weightedProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [Lagrange.nodal_erase_eq_nodal_div hi]
  rfl

theorem numerator_eval (m : ℕ) (points a b : ℕ → K) (z : K)
    (hAway : ∀ i<m,z≠points i) :
    (numerator m points a b).eval z=(pointProduct m points).eval z*cauchySum m points a b z := by
  unfold numerator weightedProduct cauchySum
  simp only [eval_finsetSum,eval_mul,eval_C]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hzi : z-points i≠0:=sub_ne_zero.mpr (hAway i (Finset.mem_range.mp hi))
  have hFactor : (pointProduct m points).eval z=
      (z-points i)*(Lagrange.nodal ((Finset.range m).erase i) points).eval z := by
    simpa only [pointProduct,eval_mul,eval_sub,eval_X,eval_C] using
      congrArg (fun P : K[X]=>P.eval z) (Lagrange.nodal_eq_mul_nodal_erase hi)
  have hErase : (Lagrange.nodal ((Finset.range m).erase i) points).eval z=
      (pointProduct m points).eval z/(z-points i) := by
    apply (eq_div_iff hzi).2
    rw [hFactor]
    ring
  rw [hErase]
  ring

theorem denominator_ne_zero (m : ℕ) (points : ℕ → K) (z : K)
    (hAway : ∀ i<m,z≠points i) : (pointProduct m points).eval z≠0 := by
  exact Lagrange.eval_nodal_not_at_node (fun i hi=>hAway i (Finset.mem_range.mp hi))

theorem numerator_div_denominator (m : ℕ) (points a b : ℕ → K) (z : K)
    (hAway : ∀ i<m,z≠points i) :
    (numerator m points a b).eval z/(pointProduct m points).eval z=cauchySum m points a b z := by
  rw [numerator_eval m points a b z hAway]
  exact mul_div_cancel_left₀ _ (denominator_ne_zero m points z hAway)

theorem numerator_zero (points a b : ℕ → K) : numerator 0 points a b=0 := by
  simp [numerator,weightedProduct]

end NLAScalarCauchyNumeratorAlgebra
