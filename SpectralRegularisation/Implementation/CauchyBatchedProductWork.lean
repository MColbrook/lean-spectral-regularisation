module

public import SpectralRegularisation.Implementation.BatchedModularAlgorithmWork
public import SpectralRegularisation.Implementation.CauchyLikeProductReductionWork

@[expose] public section

/-! Exact endpoint connecting the constructed degree-halving polynomial
algorithm to a Cauchy-like matrix times an arbitrary dense right factor.
All polynomial inputs are explicitly interpolated from ordinary node,
generator and RHS values. There is NO displacement premise on the RHS.
This is mathematical algorithm correctness, not yet a uniform RAM trace or
the source's fast structured-multiplication operation bound. BJMS2017 source
and unchanged reused Newton/Toom algebra are attributed in the component files. -/
set_option autoImplicit false
noncomputable section
namespace NLACauchyBatchedProduct
open Polynomial Matrix NLACauchyPolynomialReduction NLABatchedModularAlgorithm
open scoped BigOperators Classical

variable {K : Type*} [Field K] {n w r : ℕ}

theorem interpolation_degree (nodes : Fin n → K) (hNodes : Function.Injective nodes)
    (values : Fin n → K) : (interpolation nodes values).degree<n := by
  simpa only [interpolation,Finset.card_univ,Fintype.card_fin] using
    (Lagrange.degree_interpolate_lt (s:=Finset.univ) (v:=nodes) (r:=values)
      (fun _ _ _ _ he => hNodes he))

theorem nodePolynomial_natDegree (nodes : Fin n → K) : (nodePolynomial nodes).natDegree=n := by
  simp only [nodePolynomial,Lagrange.natDegree_nodal,Finset.card_univ,Fintype.card_fin]

def computedProductPolynomial (a b : Fin n → K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K) : Fin r → K[X] :=
  computedModularSum n (n+1) (nodePolynomial b)
    (leftPolynomial a U) (rightPolynomial b V) (rhsPolynomial b B)

theorem computedProductPolynomial_eq_modularSum (a b : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (U : Matrix (Fin n) (Fin w) K) (V : Matrix (Fin w) (Fin n) K)
    (B : Matrix (Fin n) (Fin r) K) :
    computedProductPolynomial a b U V B=modularSum a b U V B := by
  have hU : ∀ l,(leftPolynomial a U l).degree<n+1 := by
    intro l
    have h := interpolation_degree a ha (fun i => U i l)
    exact h.trans_le (by exact_mod_cast Nat.le_succ n)
  have hV : ∀ l,(rightPolynomial b V l).degree<n := by
    intro l
    exact interpolation_degree b hb _
  have hW : ∀ k,(rhsPolynomial b B k).degree<n := by
    intro k
    exact interpolation_degree b hb _
  exact computedModularSum_correct n (n+1) (by omega) (nodePolynomial b)
    (leftPolynomial a U) (rightPolynomial b V) (rhsPolynomial b B)
    (nodePolynomial_monic b) (nodePolynomial_natDegree b) hU hV hW

def computedCauchyProduct (a b : Fin n → K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K) : Matrix (Fin n) (Fin r) K :=
  fun i k => (computedProductPolynomial a b U V B k).eval (a i)/(nodePolynomial b).eval (a i)

/-- All orders and widths, including n=0/w=0/r=0, with no RHS displacement
or quotient/reciprocal/core-result witness. Every division denominator is
nonzero by the actual distinct/disjoint node hypotheses in the reduction. -/
theorem computedCauchyProduct_correct (a b : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) :
    computedCauchyProduct a b U V B=A*B := by
  have h := product_eq_modular_evaluation a b ha hb hApart A U V B hDisp
  change (fun i k => (computedProductPolynomial a b U V B k).eval (a i)/
    (nodePolynomial b).eval (a i))=A*B
  rw [computedProductPolynomial_eq_modularSum a b ha hb U V B]
  exact h.symm

end NLACauchyBatchedProduct
