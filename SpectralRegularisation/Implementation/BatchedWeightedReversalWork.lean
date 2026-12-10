module

public import SpectralRegularisation.Implementation.BatchedModularReversalWork

@[expose] public section

/-! The weighted quotient row is reconstructed from ONE degree-halving
truncated-product core, rather than independently executing all scalar
Cauchy transforms. These are exact BJMS2017 Section5 algebraic identities;
no polynomial-matrix RAM execution or cost follows merely from the citation. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedWeightedReversal
open Polynomial Matrix NLABatchedModularReversal NLABatchedModularCore
open scoped BigOperators Classical

variable {K : Type*} [Field K] {α β : ℕ}

theorem reflect_sum {ι : Type*} (s : Finset ι) (N : ℕ) (p : ι → K[X]) :
    (∑ i∈s,p i).reflect N=∑ i∈s,(p i).reflect N := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Polynomial.reflect_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha,Polynomial.reflect_add,ih]

theorem reflect_weighted (c d : ℕ) (hc : 0<c) (hd : 0<d)
    (U : Fin α → K[X]) (M : Matrix (Fin α) (Fin β) K[X])
    (hU : ∀ l,(U l).degree<c) (hM : ∀ l j,(M l j).degree<d) :
    (fun j => (weighted U M j).reflect (c+d-2))=
      weighted (fun l => (U l).reflect (c-1)) (fun l j => (M l j).reflect (d-1)) := by
  funext j
  dsimp only [weighted]
  rw [reflect_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hu := NLANewtonDivisionAlgebra.natDegree_lt_of_support c (U l) hc (hU l)
  have hm := NLANewtonDivisionAlgebra.natDegree_lt_of_support d (M l j) hd (hM l j)
  have hi : c-1+(d-1)=c+d-2 := by omega
  rw [←hi]
  exact Polynomial.reflect_mul (U l) (M l j) (by omega) (by omega)

def reversedWeights (m : ℕ) (U : Fin α → K[X]) : Fin α → K[X] :=
  fun l => (U l).reflect (m-1)

/-- The weighted quotients come from a single weighted truncated-product
row after one final bounded reversal. The reciprocal is computed by inverseAt. -/
theorem weighted_quotients_from_prepared (n m : ℕ) (hn : 2≤n) (hm : 0< m)
    (Q : K[X]) (U V : Fin α → K[X]) (W : Fin β → K[X])
    (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ l,(U l).degree< m) (hV : ∀ l,(V l).degree<n) (hW : ∀ j,(W j).degree<n) :
    weighted U (quotientProducts n Q V W)=
      (fun j => (weighted (reversedWeights m U) (preparedProducts n Q V W) j).reflect (m+n-3)) := by
  have hRev : ∀ l,(reversedWeights m U l).degree< m := by
    intro l
    exact NLANewtonDivisionAlgebra.reflect_support m (U l) hm (hU l)
  have hProd : ∀ l j,(preparedProducts n Q V W l j).degree<((n-1 : ℕ) : WithBot ℕ) := by
    intro l j
    exact NLANewtonReciprocal.truncate_degree (n-1) _
  have h := reflect_weighted m (n-1) hm (by omega)
    (reversedWeights m U) (preparedProducts n Q V W) hRev hProd
  have hi : m+(n-1)-2=m+n-3 := by omega
  have hi2 : n-1-1=n-2 := by omega
  rw [hi,hi2] at h
  rw [quotientProducts_eq_reflected n hn Q V W hQ hQn hV hW]
  simpa only [reversedWeights,Polynomial.reflect_reflect] using h.symm

theorem weighted_remainders_from_prepared (n m : ℕ) (hn : 2≤n) (hm : 0< m)
    (Q : K[X]) (U V : Fin α → K[X]) (W : Fin β → K[X])
    (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ l,(U l).degree< m) (hV : ∀ l,(V l).degree<n) (hW : ∀ j,(W j).degree<n) :
    (fun j => ∑ l,U l*((V l*W j) %ₘ Q))=
      (fun j => (∑ l,U l*V l)*W j-Q*
        (weighted (reversedWeights m U) (preparedProducts n Q V W) j).reflect (m+n-3)) := by
  rw [weighted_remainders_from_quotients]
  have he := weighted_quotients_from_prepared n m hn hm Q U V W hQ hQn hU hV hW
  funext j
  have hj := congrFun he j
  change (∑ l,U l*(V l*W j /ₘ Q))=_ at hj
  rw [hj]

def singleLeft (n : ℕ) (Q : K[X]) (V : Fin α → K[X]) : Matrix (Fin α) (Fin 1) K[X] :=
  fun l _ => preparedLeft n Q (V l)

def singleRight (n : ℕ) (W : Fin β → K[X]) : Matrix (Fin β) (Fin 1) K[X] :=
  fun j _ => preparedRight n (W j)

theorem preparedProducts_eq_truncatedGram (n : ℕ) (Q : K[X])
    (V : Fin α → K[X]) (W : Fin β → K[X]) :
    preparedProducts n Q V W=truncatedGram (n-1) (singleLeft n Q V) (singleRight n W) := by
  funext l j
  simp [preparedProducts,truncatedGram,singleLeft,singleRight,NLANewtonReciprocal.truncate]

/-- An actual algebraic core computation suffices for the weighted modular
sum when the truncation length is dyadic. Padding a general length and the
RAM refinement/cost are deliberately not assumed by this statement. -/
theorem weighted_remainders_from_core (n m depth h : ℕ) (hn : 2≤n) (hm : 0< m)
    (hPrecision : n-1=2^depth*h)
    (Q : K[X]) (U V : Fin α → K[X]) (W : Fin β → K[X])
    (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ l,(U l).degree< m) (hV : ∀ l,(V l).degree<n) (hW : ∀ j,(W j).degree<n) :
    (fun j => ∑ l,U l*((V l*W j) %ₘ Q))=
      (fun j => (∑ l,U l*V l)*W j-Q*
        (core depth h (reversedWeights m U) (singleLeft n Q V) (singleRight n W) j).reflect (m+n-3)) := by
  rw [weighted_remainders_from_prepared n m hn hm Q U V W hQ hQn hU hV hW,
    preparedProducts_eq_truncatedGram, hPrecision,←core_correct]

end NLABatchedWeightedReversal
