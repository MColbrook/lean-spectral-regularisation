module

public import SpectralRegularisation.Implementation.CauchyNodeArrayAlgebraWork

@[expose] public section

/-! Raw node/weight identity linking the Cauchy right polynomial to the
existing weighted-product tree. The old interpolation formulas and the six
compiled node-array helpers are reused through public interfaces only.
Distinct nodes are necessary for the inverse nodal-weight cancellation.
No runtime, prepared denominator table, or interpolation oracle is asserted.
-/
noncomputable section
set_option autoImplicit false
namespace NLACauchyRightWeightedProduct
open Polynomial NLAPolynomialInterpolationAlgebra NLACauchyPolynomialReduction
variable {K : Type*} [Field K]

theorem derivative_scaled_nodeWeight (n : ℕ) (nodes weights : ℕ→K)
    (hDistinct : Set.InjOn nodes (Finset.range n)) (j : ℕ) (hj : j<n) :
    NLAPolynomialInterpolationAlgebra.nodeWeight n nodes
      (fun i => (pointProduct n nodes).derivative.eval (nodes i)*weights i) j=weights j := by
  have hne:=derivative_eval_ne_zero n nodes hDistinct j hj
  dsimp [NLAPolynomialInterpolationAlgebra.nodeWeight]
  apply (div_eq_iff hne).2
  exact mul_comm _ _

theorem interpolation_inverse_weights (n : ℕ) (nodes weights : ℕ→K)
    (hDistinct : Set.InjOn nodes (Finset.range n)) :
    interpolation (fun j : Fin n => nodes j.val)
      (fun j => (NLACauchyPolynomialReduction.nodeWeight (fun i : Fin n => nodes i.val) j)⁻¹*weights j.val)=
    interpolant n nodes (fun i => (pointProduct n nodes).derivative.eval (nodes i)*weights i) := by
  rw [NLACauchyNodeArrayAlgebra.scalar_interpolant_eq n nodes _ hDistinct]
  congr 1
  funext j
  rw [NLACauchyNodeArrayAlgebra.inverse_node_weight_eq_derivative]

theorem rightPolynomial_eq_weightedProduct (n w : ℕ) (nodes : ℕ→K)
    (weights : Fin w→ℕ→K) (hDistinct : Set.InjOn nodes (Finset.range n)) (l : Fin w) :
    rightPolynomial (fun j : Fin n => nodes j.val)
      (fun a j => weights a j.val) l=
    weightedProduct (Finset.range n) nodes (weights l) := by
  classical
  unfold rightPolynomial
  rw [interpolation_inverse_weights n nodes (weights l) hDistinct,
    interpolant_eq_weightedProduct]
  unfold weightedProduct
  apply Finset.sum_congr rfl
  intro j hj
  rw [derivative_scaled_nodeWeight n nodes (weights l) hDistinct j (Finset.mem_range.mp hj)]

end NLACauchyRightWeightedProduct
end
