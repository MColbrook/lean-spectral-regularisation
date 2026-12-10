module

/- Balanced weighted-cofactor interpolation tree, with actual inactive leaves0
   paired with product leaves1. Algebra only; the RAM implementation is separate. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationAlgebraWork
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationTreeAlgebra
open Polynomial NLAPolynomialInterpolationAlgebra
variable {K : Type*} [Field K]

theorem nodal_union (s t : Finset ℕ) (h : Disjoint s t) (points : ℕ → K) :
    Lagrange.nodal (s ∪ t) points = Lagrange.nodal s points * Lagrange.nodal t points := by
  exact Finset.prod_union h

theorem weightedProduct_union (s t : Finset ℕ) (h : Disjoint s t)
    (points weights : ℕ → K) :
    weightedProduct (s ∪ t) points weights =
      weightedProduct s points weights * Lagrange.nodal t points +
        Lagrange.nodal s points * weightedProduct t points weights := by
  unfold weightedProduct
  rw [Finset.sum_union h, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (fun a b : K[X] => a+b)
  · apply Finset.sum_congr rfl
    intro i hi
    have hit : i ∉ t := fun ht => Finset.disjoint_left.mp h hi ht
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hit,
      nodal_union _ _ (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h)]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have his : i ∉ s := fun hs => Finset.disjoint_left.mp h hs hi
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem his,
      nodal_union _ _ (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) h)]
    ring

def activeSet (m h j : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i => j*2^h ≤ i ∧ i < (j+1)*2^h)

theorem activeSet_zero (m j : ℕ) :
    activeSet m 0 j = if j < m then {j} else ∅ := by
  ext i
  simp only [activeSet, pow_zero, Nat.mul_one, Finset.mem_filter, Finset.mem_range]
  split <;> simp_all <;> omega

theorem activeSet_split (m h j : ℕ) :
    activeSet m (h+1) j = activeSet m h (2*j) ∪ activeSet m h (2*j+1) := by
  ext i
  simp only [activeSet, Finset.mem_filter, Finset.mem_range, Finset.mem_union, pow_succ]
  have h₁ : j*(2^h*2) = (2*j)*2^h := by ring
  have h₂ : (j+1)*(2^h*2) = (2*j+1+1)*2^h := by ring
  have h₃ : (2*j+1)*2^h = (2*j)*2^h+2^h := by ring
  have h₄ : (2*j+1+1)*2^h = (2*j+1)*2^h+2^h := by ring
  rw [h₁,h₂]
  omega

theorem activeSet_disjoint (m h j : ℕ) :
    Disjoint (activeSet m h (2*j)) (activeSet m h (2*j+1)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [activeSet, Finset.mem_filter, Finset.mem_range] at hi hj
  omega

theorem activeSet_root (m h : ℕ) (hm : m ≤ 2^h) : activeSet m h 0 = Finset.range m := by
  ext i
  simp only [activeSet, Finset.mem_filter, Finset.mem_range, Nat.zero_mul,
    Nat.zero_add, Nat.one_mul]
  omega

theorem activeSet_card_le (m h j : ℕ) : (activeSet m h j).card ≤ 2^h := by
  calc
    _ ≤ (Finset.Ico (j*2^h) ((j+1)*2^h)).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    _ = 2^h := by
      rw [Nat.card_Ico]
      have he : (j+1)*2^h = j*2^h+2^h := by ring
      rw [he, Nat.add_sub_cancel_left]

theorem weightedProduct_degree (s : Finset ℕ) (points weights : ℕ → K) :
    (weightedProduct s points weights).degree < (s.card : WithBot ℕ) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [weightedProduct_empty]
  apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  apply lt_of_le_of_lt (show (s.sup fun i =>
      (C (weights i) * Lagrange.nodal (s.erase i) points).degree) ≤
      ((s.card-1 : ℕ) : WithBot ℕ) from ?_) ?_
  · apply Finset.sup_le
    intro i hi
    calc
      _ ≤ (0 : WithBot ℕ) + ((s.card-1 : ℕ) : WithBot ℕ) :=
        Polynomial.degree_mul_le_of_le Polynomial.degree_C_le
          (by simp [Finset.card_erase_of_mem hi])
      _ = _ := zero_add _
  · exact_mod_cast (Nat.sub_lt hs.card_pos (by decide : 0 < 1))

def productNode (m : ℕ) (points : ℕ → K) : ℕ → ℕ → K[X]
  | 0,j => if j < m then X-C (points j) else 1
  | h+1,j => productNode m points h (2*j) * productNode m points h (2*j+1)

def weightedNode (m : ℕ) (points weights : ℕ → K) : ℕ → ℕ → K[X]
  | 0,j => if j < m then C (weights j) else 0
  | h+1,j => weightedNode m points weights h (2*j) * productNode m points h (2*j+1) +
      productNode m points h (2*j) * weightedNode m points weights h (2*j+1)

theorem productNode_eq_nodal (m : ℕ) (points : ℕ → K) (h j : ℕ) :
    productNode m points h j = Lagrange.nodal (activeSet m h j) points := by
  induction h generalizing j with
  | zero => rw [activeSet_zero]; split <;> simp_all [productNode, Lagrange.nodal]
  | succ h ih =>
    rw [productNode, ih, ih, activeSet_split,
      nodal_union _ _ (activeSet_disjoint m h j)]

theorem weightedNode_eq_weightedProduct (m : ℕ) (points weights : ℕ → K) (h j : ℕ) :
    weightedNode m points weights h j = weightedProduct (activeSet m h j) points weights := by
  induction h generalizing j with
  | zero => rw [activeSet_zero]; split <;> simp_all [weightedNode,
      weightedProduct_singleton, weightedProduct_empty]
  | succ h ih =>
    rw [weightedNode, ih, ih, productNode_eq_nodal, productNode_eq_nodal,
      activeSet_split, weightedProduct_union _ _ (activeSet_disjoint m h j)]

theorem weightedNode_root_eq_interpolant (m h : ℕ) (points values : ℕ → K)
    (hm : m ≤ 2^h) :
    weightedNode m points (nodeWeight m points values) h 0 = interpolant m points values := by
  rw [weightedNode_eq_weightedProduct, activeSet_root m h hm,
    interpolant_eq_weightedProduct]

theorem weightedNode_degree (m : ℕ) (points weights : ℕ → K) (h j : ℕ) :
    (weightedNode m points weights h j).degree < ((2^h : ℕ) : WithBot ℕ) := by
  rw [weightedNode_eq_weightedProduct]
  exact (weightedProduct_degree _ points weights).trans_le (by
    exact_mod_cast activeSet_card_le m h j)

end NLAPolynomialInterpolationTreeAlgebra
