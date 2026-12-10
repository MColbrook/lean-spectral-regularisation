module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace NLAUpperHullGeometry

open scoped BigOperators

abbrev Vertex := ℕ × ℝ

def lineValue (v : Vertex) (t : ℝ) : ℝ := v.2 + (v.1 : ℝ) * t

/-- A middle point below the endpoint chord can never maximize the affine
    coefficient envelope on its own. Strict abscissa order is explicit. -/
theorem chord_dominates_middle (i j k u v w t : ℝ) (hij : i < j) (hjk : j < k)
    (h : (k-i)*v ≤ (k-j)*u + (j-i)*w) :
    v+j*t ≤ max (u+i*t) (w+k*t) := by
  by_contra hn
  have hm : max (u+i*t) (w+k*t) < v+j*t := lt_of_not_ge hn
  have hl := (le_max_left (u+i*t) (w+k*t)).trans_lt hm
  have hr := (le_max_right (u+i*t) (w+k*t)).trans_lt hm
  have hL := mul_lt_mul_of_pos_left hl (sub_pos.mpr hjk)
  have hR := mul_lt_mul_of_pos_left hr (sub_pos.mpr hij)
  nlinarith

theorem max_delete_middle (l m r rest : ℝ) (h : m ≤ max l r) :
    max l (max m (max r rest)) = max l (max r rest) := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact h.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
    · exact le_max_right _ _
  · exact max_le (le_max_left _ _)
      ((le_max_right _ _).trans (le_max_right _ _))

def envelope (base : ℝ) (vertices : List Vertex) (t : ℝ) : ℝ :=
  vertices.foldr (fun v rest => max (lineValue v t) rest) base

def removable (a b c : Vertex) : Prop :=
  a.1 < b.1 ∧ b.1 < c.1 ∧
    ((c.1 : ℝ)-(a.1 : ℝ))*b.2 ≤
      ((c.1 : ℝ)-(b.1 : ℝ))*a.2 + ((b.1 : ℝ)-(a.1 : ℝ))*c.2

theorem removable_dominates (a b c : Vertex) (h : removable a b c) (t : ℝ) :
    lineValue b t ≤ max (lineValue a t) (lineValue c t) := by
  exact chord_dominates_middle _ _ _ _ _ _ t
    (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) h.2.2

/-- Mathematical monotone-stack insertion. The comparison must separately be
    implemented by positive coefficient powers; no log-comparison RAM opcode
    is introduced here. The stack's largest index is at its head. -/
def insertVertex (stack : List Vertex) (v : Vertex) : List Vertex := by
  classical
  exact match stack with
  | b :: a :: rest =>
    if removable a b v then insertVertex (a :: rest) v else v :: b :: a :: rest
  | _ => v :: stack
termination_by stack.length

theorem insertVertex_envelope (stack : List Vertex) (v : Vertex) (base t : ℝ) :
    envelope base (insertVertex stack v) t = max (lineValue v t) (envelope base stack t) := by
  induction stack with
  | nil => simp [insertVertex, envelope]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertVertex, envelope]
    | cons a rest =>
      rw [insertVertex]
      split_ifs with h
      · rw [ih]
        symm
        apply max_delete_middle
        rw [max_comm]
        exact removable_dominates a b v h t
      · rfl

theorem sum_max_ge_linear {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (n : ℝ) * t ≤ ∑ j, max t (x j) := by
  calc
    (n : ℝ) * t = ∑ _j : Fin n, t := by simp
    _ ≤ ∑ j, max t (x j) := Finset.sum_le_sum (fun j _ => le_max_left _ _)

theorem sum_max_eq_linear {n : ℕ} (x : Fin n → ℝ) (t : ℝ)
    (hx : ∀ j, x j ≤ t) : ∑ j, max t (x j) = (n : ℝ) * t := by
  simp_rw [max_eq_left (hx _)]
  simp

/-- Appending a hull edge of integer width k adds k repeated breakpoints.
    This identity is the coefficient-envelope to hinge-list transition. -/
theorem hinge_edge_extension {n : ℕ} (x : Fin n → ℝ) (β c t : ℝ) (k : ℕ)
    (hx : ∀ j, x j ≤ β) :
    max (c + ∑ j, max t (x j))
        (c - (k : ℝ)*β + ((n : ℝ)+(k : ℝ))*t) =
      c - (k : ℝ)*β + (∑ j, max t (x j)) + (k : ℝ)*max t β := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases le_total t β with ht | ht
  · have hs := sum_max_ge_linear x t
    have hm : c - (k : ℝ)*β + ((n : ℝ)+(k : ℝ))*t ≤ c + ∑ j, max t (x j) := by
      nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
    rw [max_eq_left hm, max_eq_right ht]
    ring
  · have hs := sum_max_eq_linear x t (fun j => (hx j).trans ht)
    rw [hs]
    have hm : c + (n : ℝ)*t ≤ c - (k : ℝ)*β + ((n : ℝ)+(k : ℝ))*t := by
      nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
    rw [max_eq_right hm, max_eq_left ht]
    ring

def edgeBreak (a b : Vertex) : ℝ := (a.2-b.2) / ((b.1 : ℝ)-(a.1 : ℝ))

theorem edgeBreak_increase_iff (a b c : Vertex) (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    edgeBreak a b < edgeBreak b c ↔
      ((c.1 : ℝ)-(b.1 : ℝ))*a.2 + ((b.1 : ℝ)-(a.1 : ℝ))*c.2 <
        ((c.1 : ℝ)-(a.1 : ℝ))*b.2 := by
  have hA : 0 < (b.1 : ℝ)-(a.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hB : 0 < (c.1 : ℝ)-(b.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hbc)
  rw [edgeBreak, edgeBreak, div_lt_div_iff₀ hA hB]
  constructor <;> intro h <;> nlinarith

/-- Adjacent breakpoints increase in ascending abscissa order; the stack
    stores those vertices in descending order. -/
def strictHull : List Vertex → Prop
  | c :: b :: a :: rest => edgeBreak a b < edgeBreak b c ∧ strictHull (b :: a :: rest)
  | _ => True

theorem strictHull_tail (b : Vertex) (tail : List Vertex) (h : strictHull (b :: tail)) :
    strictHull tail := by
  cases tail with
  | nil => trivial
  | cons a rest =>
    cases rest with
    | nil => trivial
    | cons c rest => exact h.2

theorem insertVertex_ordered (stack : List Vertex) (v : Vertex)
    (hOrder : stack.Pairwise (fun b a => a.1 < b.1))
    (hAbove : ∀ a ∈ stack, a.1 < v.1) :
    (insertVertex stack v).Pairwise (fun b a => a.1 < b.1) := by
  induction stack with
  | nil => simp [insertVertex]
  | cons b tail ih =>
    cases tail with
    | nil => simpa [insertVertex] using List.pairwise_cons.mpr ⟨hAbove, hOrder⟩
    | cons a rest =>
      rw [insertVertex]
      split_ifs with h
      · exact ih hOrder.tail (fun a ha => hAbove a (List.mem_cons_of_mem b ha))
      · exact List.pairwise_cons.mpr ⟨hAbove, hOrder⟩

theorem insertVertex_strictHull (stack : List Vertex) (v : Vertex)
    (hOrder : stack.Pairwise (fun b a => a.1 < b.1)) (hHull : strictHull stack)
    (hAbove : ∀ a ∈ stack, a.1 < v.1) : strictHull (insertVertex stack v) := by
  induction stack with
  | nil => simp [insertVertex, strictHull]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertVertex, strictHull]
    | cons a rest =>
      rw [insertVertex]
      split_ifs with h
      · exact ih hOrder.tail (strictHull_tail b (a::rest) hHull)
          (fun a ha => hAbove a (List.mem_cons_of_mem b ha))
      · have hab : a.1 < b.1 := (List.pairwise_cons.mp hOrder).1 a (by simp)
        have hbV : b.1 < v.1 := hAbove b (by simp)
        have hNot : ¬ (((v.1 : ℝ)-(a.1 : ℝ))*b.2 ≤
            ((v.1 : ℝ)-(b.1 : ℝ))*a.2 + ((b.1 : ℝ)-(a.1 : ℝ))*v.2) := by
          intro hh
          exact h ⟨hab, hbV, hh⟩
        exact ⟨(edgeBreak_increase_iff a b v hab hbV).mpr (lt_of_not_ge hNot), hHull⟩

/-- Abstract pop count, for amortized stack accounting only. A later machine
    refinement must charge each comparison, power and memory operation. -/
def insertionPops (stack : List Vertex) (v : Vertex) : ℕ := by
  classical
  exact match stack with
  | b :: a :: rest =>
    if removable a b v then insertionPops (a :: rest) v + 1 else 0
  | _ => 0
termination_by stack.length

theorem insertion_length_balance (stack : List Vertex) (v : Vertex) :
    (insertVertex stack v).length + insertionPops stack v = stack.length + 1 := by
  induction stack with
  | nil => simp [insertVertex, insertionPops]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertVertex, insertionPops]
    | cons a rest =>
      rw [insertVertex, insertionPops]
      split_ifs with h <;> simp_all
      omega

def scanHull : List Vertex → List Vertex → List Vertex
  | [], stack => stack
  | v :: rest, stack => scanHull rest (insertVertex stack v)

def scanPops : List Vertex → List Vertex → ℕ
  | [], _ => 0
  | v :: rest, stack => insertionPops stack v + scanPops rest (insertVertex stack v)

theorem scan_length_balance (points stack : List Vertex) :
    (scanHull points stack).length + scanPops points stack = stack.length + points.length := by
  induction points generalizing stack with
  | nil => simp [scanHull, scanPops]
  | cons v rest ih =>
    have h := ih (insertVertex stack v)
    have hp := insertion_length_balance stack v
    simp only [scanHull, scanPops, List.length_cons]
    omega

theorem total_stack_tests_le_twice (points : List Vertex) :
    points.length + scanPops points [] ≤ 2 * points.length := by
  have h := scan_length_balance points []
  simp only [List.length_nil, zero_add] at h
  omega

end NLAUpperHullGeometry

end
