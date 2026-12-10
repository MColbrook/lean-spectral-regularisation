module

public import SpectralRegularisation.Implementation.CauchyLikePolynomialReductionWork
public import SpectralRegularisation.Implementation.PolynomialInterpolationAlgebraWork

@[expose] public section

/-! Exact finite-index bridge from the old executed scalar interpolation
and product-tree polynomial models to the frozen Cauchy55 reduction. These
are mathematical array views; no execution or time bound is inferred. -/
noncomputable section
namespace NLACauchyNodeArrayAlgebra
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

theorem finite_injective (n : ℕ) (nodes : ℕ → K)
    (h : Set.InjOn nodes (↑(Finset.range n))) : Function.Injective (fun i : Fin n=>nodes i.val) := by
  intro i j he
  apply Fin.ext
  exact h (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) he

theorem scalar_interpolant_eq (n : ℕ) (nodes values : ℕ → K)
    (h : Set.InjOn nodes (↑(Finset.range n))) :
    NLAPolynomialInterpolationAlgebra.interpolant n nodes values=
      NLACauchyPolynomialReduction.interpolation (fun i : Fin n=>nodes i.val) (fun i=>values i.val) := by
  apply (NLAPolynomialInterpolationAlgebra.interpolant_unique n nodes values h _ ?_ ?_).symm
  · simpa only [NLACauchyPolynomialReduction.interpolation,Finset.card_univ,Fintype.card_fin] using
      (Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n=>values i.val)
        (fun i _ j _ he=>finite_injective n nodes h he))
  · intro i hi
    exact NLACauchyPolynomialReduction.interpolation_eval (fun j : Fin n=>nodes j.val) (finite_injective n nodes h)
      (fun j=>values j.val) ⟨i,hi⟩

theorem node_polynomial_eq (n : ℕ) (nodes : ℕ → K) :
    NLACauchyPolynomialReduction.nodePolynomial (fun i : Fin n=>nodes i.val)=
      NLAPolynomialInterpolationAlgebra.pointProduct n nodes := by
  simpa only [NLACauchyPolynomialReduction.nodePolynomial,NLAPolynomialInterpolationAlgebra.pointProduct,
    Lagrange.nodal] using
      (Fin.prod_univ_eq_prod_range (fun i=>X-C (nodes i)) n)

theorem point_product_monic (n : ℕ) (nodes : ℕ → K) :
    (NLAPolynomialInterpolationAlgebra.pointProduct n nodes).Monic := by
  rw [←node_polynomial_eq]
  exact NLACauchyPolynomialReduction.nodePolynomial_monic _

theorem point_product_natDegree (n : ℕ) (nodes : ℕ → K) :
    (NLAPolynomialInterpolationAlgebra.pointProduct n nodes).natDegree=n := by
  have hd:=NLACauchyPolynomialReduction.nodePolynomial_degree (fun i : Fin n=>nodes i.val)
  rw [node_polynomial_eq,Polynomial.degree_eq_natDegree (point_product_monic n nodes).ne_zero] at hd
  exact_mod_cast hd

theorem inverse_node_weight_eq_derivative (n : ℕ) (nodes : ℕ → K) (j : Fin n) :
    (NLACauchyPolynomialReduction.nodeWeight (fun i : Fin n=>nodes i.val) j)⁻¹=
      (NLAPolynomialInterpolationAlgebra.pointProduct n nodes).derivative.eval (nodes j.val) := by
  rw [NLACauchyPolynomialReduction.nodeWeight,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),inv_inv]
  rw [←node_polynomial_eq]
  rfl

end NLACauchyNodeArrayAlgebra
