module

public import SpectralRegularisation

@[expose] public section

/-! Exact Cauchy-like multiplication reduction, following the polynomial core in Bostan,
Jeannerod, Mouilleron and Schost (2017), Section5, Theorems5.1/5.5. DOI: 10.1137/16M1062855.
These are new algebraic proofs, not imported algorithms or cost certificates. -/
set_option autoImplicit false
noncomputable section
namespace NLACauchyPolynomialReduction
open Polynomial Matrix
open scoped BigOperators Classical

variable {K : Type*} [Field K] {n w r : ℕ}

def interpolation (nodes : Fin n → K) (values : Fin n → K) : K[X] :=
  Lagrange.interpolate Finset.univ nodes values

def nodePolynomial (nodes : Fin n → K) : K[X] :=
  Lagrange.nodal Finset.univ nodes

def nodeWeight (nodes : Fin n → K) (j : Fin n) : K :=
  Lagrange.nodalWeight Finset.univ nodes j

def leftPolynomial (a : Fin n → K) (U : Matrix (Fin n) (Fin w) K) (l : Fin w) : K[X] :=
  interpolation a (fun i => U i l)

def rightPolynomial (b : Fin n → K) (V : Matrix (Fin w) (Fin n) K) (l : Fin w) : K[X] :=
  interpolation b (fun j => (nodeWeight b j)⁻¹*V l j)

def rhsPolynomial (b : Fin n → K) (B : Matrix (Fin n) (Fin r) K) (k : Fin r) : K[X] :=
  interpolation b (fun j => B j k)

def weightedRemainder (b : Fin n → K) (V : Matrix (Fin w) (Fin n) K)
    (B : Matrix (Fin n) (Fin r) K) (l : Fin w) (k : Fin r) : K[X] :=
  (rightPolynomial b V l*rhsPolynomial b B k) %ₘ nodePolynomial b

def modularSum (a b : Fin n → K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K) (k : Fin r) : K[X] :=
  ∑ l, leftPolynomial a U l*weightedRemainder b V B l k

theorem interpolation_eval (nodes : Fin n → K) (hNodes : Function.Injective nodes)
    (values : Fin n → K) (j : Fin n) :
    (interpolation nodes values).eval (nodes j)=values j :=
  Lagrange.eval_interpolate_at_node values
    (fun _ _ _ _ he => hNodes he) (Finset.mem_univ j)

theorem nodePolynomial_monic (nodes : Fin n → K) : (nodePolynomial nodes).Monic :=
  Lagrange.nodal_monic

theorem nodePolynomial_degree (nodes : Fin n → K) : (nodePolynomial nodes).degree=n := by
  simp only [nodePolynomial,Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin]

theorem nodeWeight_ne_zero (nodes : Fin n → K) (hNodes : Function.Injective nodes) (j : Fin n) :
    nodeWeight nodes j≠0 :=
  Lagrange.nodalWeight_ne_zero (fun _ _ _ _ he => hNodes he) (Finset.mem_univ j)

theorem nodePolynomial_eval_ne_zero (a b : Fin n → K) (hApart : ∀ i j,a i≠b j) (i : Fin n) :
    (nodePolynomial b).eval (a i)≠0 :=
  Lagrange.eval_nodal_not_at_node (fun j _ => hApart i j)

theorem weightedRemainder_eval_node (b : Fin n → K) (hb : Function.Injective b)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (l : Fin w) (k : Fin r) (j : Fin n) :
    (weightedRemainder b V B l k).eval (b j)=(nodeWeight b j)⁻¹*V l j*B j k := by
  have hRoot : (nodePolynomial b).eval (b j)=0 := Lagrange.eval_nodal_at_node (Finset.mem_univ j)
  simp only [weightedRemainder,Polynomial.modByMonic_eq_sub_mul_div,Polynomial.eval_sub,
    Polynomial.eval_mul,hRoot,zero_mul,sub_zero,rightPolynomial,rhsPolynomial,
    interpolation_eval b hb]

theorem weightedRemainder_eq_interpolation (b : Fin n → K) (hb : Function.Injective b)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (l : Fin w) (k : Fin r) :
    weightedRemainder b V B l k=
      interpolation b (fun j => (nodeWeight b j)⁻¹*V l j*B j k) := by
  have hDegree : (weightedRemainder b V B l k).degree < (Finset.univ : Finset (Fin n)).card := by
    simpa only [weightedRemainder,nodePolynomial,Lagrange.degree_nodal] using
      Polynomial.degree_modByMonic_lt (rightPolynomial b V l*rhsPolynomial b B k) (nodePolynomial_monic b)
  have he := Lagrange.eq_interpolate (fun _ _ _ _ he => hb he) hDegree
  change weightedRemainder b V B l k=
    interpolation b (fun j => (weightedRemainder b V B l k).eval (b j)) at he
  rw [he]
  apply congrArg (interpolation b)
  funext j
  exact weightedRemainder_eval_node b hb V B l k j

theorem weightedRemainder_eval (b : Fin n → K) (hb : Function.Injective b)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (l : Fin w) (k : Fin r) (x : K) (hx : ∀ j,x≠b j) :
    (weightedRemainder b V B l k).eval x=
      (nodePolynomial b).eval x*∑ j,(x-b j)⁻¹*V l j*B j k := by
  rw [weightedRemainder_eq_interpolation b hb V B l k]
  dsimp only [interpolation]
  rw [Lagrange.eval_interpolate_not_at_node _ (fun j _ => hx j)]
  apply congrArg (fun t : K => (nodePolynomial b).eval x*t)
  apply Finset.sum_congr rfl
  intro j _
  change nodeWeight b j*(x-b j)⁻¹*((nodeWeight b j)⁻¹*V l j*B j k)=_
  calc
    _ = (nodeWeight b j*(nodeWeight b j)⁻¹)*((x-b j)⁻¹*V l j*B j k) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (nodeWeight_ne_zero b hb j),one_mul]

theorem displacement_entry (a b : Fin n → K)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) (i j : Fin n) :
    (a i-b j)*A i j=(U*V) i j := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hDisp
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  calc _ = a i*A i j-A i j*b j := by ring
       _ = _ := he

theorem entry_eq_generator_div (a b : Fin n → K) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) (i j : Fin n) :
    A i j=(U*V) i j/(a i-b j) := by
  apply (eq_div_iff (sub_ne_zero.mpr (hApart i j))).2
  rw [mul_comm]
  exact displacement_entry a b A U V hDisp i j

end NLACauchyPolynomialReduction

