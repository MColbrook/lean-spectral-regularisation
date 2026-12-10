module

public import SpectralRegularisation.Implementation.BatchedModularCoreWork
public import SpectralRegularisation.Implementation.NewtonDivisionAlgebraWork

@[expose] public section

/-! General monic-modulus reduction for the BJMS2017 degree-halving core.
The reciprocal is the explicit finite Newton inverseAt construction, reused
with attribution from full_resolvents' unchanged Newton algebra. No quotient,
reciprocal coefficient table, matrix-product cost or execution witness is an
input. This file establishes the algebra; constructing and running the batched
polynomial-matrix algorithm remains a separate RAM obligation. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedModularReversal
open Polynomial Matrix NLANewtonReciprocal NLANewtonDivisionAlgebra
open scoped BigOperators Classical

variable {K : Type*} [Field K] {α β : ℕ}

def preparedLeft (n : ℕ) (Q v : K[X]) : K[X] :=
  truncate (n-1) (v.reflect (n-1)*inverseAt Q.reverse (n-1))

def preparedRight (n : ℕ) (w : K[X]) : K[X] := w.reflect (n-1)

theorem product_degree_lt_twice_sub_one (n : ℕ) (hn : 0<n) (v w : K[X])
    (hv : v.degree<n) (hw : w.degree<n) : (v*w).degree<(2*n-1 : ℕ) := by
  have hvn := natDegree_lt_of_support n v hn hv
  have hwn := natDegree_lt_of_support n w hn hw
  have hm : (v*w).natDegree≤v.natDegree+w.natDegree := Polynomial.natDegree_mul_le
  have hNat : (v*w).natDegree<2*n-1 := by omega
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hNat)

/-- A quotient of a product is exactly a reflected low product with the
computed reciprocal of the monic modulus. No quotient input is assumed. -/
theorem product_quotient_from_prepared (n : ℕ) (hn : 2≤n)
    (Q v w : K[X]) (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hv : v.degree<n) (hw : w.degree<n) :
    (truncate (n-1) (preparedLeft n Q v*preparedRight n w)).reflect (n-2)=
      (v*w) /ₘ Q := by
  have hp := product_degree_lt_twice_sub_one n (by omega) v w hv hw
  have hvn := natDegree_lt_of_support n v (by omega) hv
  have hwn := natDegree_lt_of_support n w (by omega) hw
  have hReflect := Polynomial.reflect_mul v w
    (show v.natDegree≤n-1 by omega) (show w.natDegree≤n-1 by omega)
  have hIndex : n-1+(n-1)=2*n-1-1 := by omega
  rw [hIndex] at hReflect
  have he := reversal_quotient (2*n-1) (v*w) Q hQ (by omega) hp
  have hLength : 2*n-1-Q.natDegree=n-1 := by omega
  have hLength2 : 2*n-1-Q.natDegree-1=n-2 := by omega
  rw [hLength2,hLength,hReflect] at he
  dsimp only [preparedLeft,preparedRight]
  rw [←truncate_product_left]
  have hMul : (v.reflect (n-1)*inverseAt Q.reverse (n-1))*w.reflect (n-1)=
      (v.reflect (n-1)*w.reflect (n-1))*inverseAt Q.reverse (n-1) := by ring
  rw [hMul]
  exact he

def quotientProducts (n : ℕ) (Q : K[X]) (V : Fin α → K[X])
    (W : Fin β → K[X]) : Matrix (Fin α) (Fin β) K[X] :=
  fun l j => V l*W j /ₘ Q

def preparedProducts (n : ℕ) (Q : K[X]) (V : Fin α → K[X])
    (W : Fin β → K[X]) : Matrix (Fin α) (Fin β) K[X] :=
  fun l j => truncate (n-1) (preparedLeft n Q (V l)*preparedRight n (W j))

theorem quotientProducts_eq_reflected (n : ℕ) (hn : 2≤n)
    (Q : K[X]) (V : Fin α → K[X]) (W : Fin β → K[X])
    (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hV : ∀ l,(V l).degree<n) (hW : ∀ j,(W j).degree<n) :
    quotientProducts n Q V W=(fun l j => (preparedProducts n Q V W l j).reflect (n-2)) := by
  funext l j
  exact (product_quotient_from_prepared n hn Q (V l) (W j) hQ hQn (hV l) (hW j)).symm

/-- The original weighted modular sum separates into an ordinary two-product
term and a weighted quotient term. This identity is unconditional in n and
all dimensions; the reflected-core computation is supplied by the preceding
derived identity when the modulus degree is at least two. -/
theorem weighted_remainders_from_quotients (Q : K[X])
    (U V : Fin α → K[X]) (W : Fin β → K[X]) :
    (fun j => ∑ l,U l*((V l*W j) %ₘ Q))=
      (fun j => (∑ l,U l*V l)*W j-Q*(∑ l,U l*((V l*W j) /ₘ Q))) := by
  funext j
  simp only [Polynomial.modByMonic_eq_sub_mul_div,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    ring
  · apply Finset.sum_congr rfl
    intro l _
    ring

end NLABatchedModularReversal
