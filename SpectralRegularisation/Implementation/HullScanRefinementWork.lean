module

public import SpectralRegularisation.Implementation.UpperHullGeometryWork
public import SpectralRegularisation.Implementation.UpperHullHingeWork

@[expose] public section

noncomputable section

namespace NLAHullScanRefinement

open NLAUpperHullGeometry NLAUpperHullHinge

theorem insertVertex_member (stack : List Vertex) (v w : Vertex) :
    w ∈ insertVertex stack v → w = v ∨ w ∈ stack := by
  induction stack with
  | nil => simp [insertVertex]
  | cons b tail ih =>
    cases tail with
    | nil => simp [insertVertex]
    | cons a rest =>
      rw [insertVertex]
      split_ifs with h
      · intro hw
        rcases ih hw with hV | hOld
        · exact Or.inl hV
        · exact Or.inr (List.mem_cons_of_mem b hOld)
      · simp only [List.mem_cons]
        tauto

def constantBase : List Vertex → ℝ → Prop
  | [], _ => False
  | [a], c => a = (0,c)
  | _ :: a :: rest, c => constantBase (a::rest) c

theorem constantBase_zeroBased (stack : List Vertex) (c : ℝ) (h : constantBase stack c) :
    zeroBased stack := by
  induction stack with
  | nil => exact h.elim
  | cons b tail ih =>
    cases tail with
    | nil => simp only [constantBase] at h; simp [zeroBased, h]
    | cons a rest => exact ih h

theorem insertVertex_constantBase (stack : List Vertex) (v : Vertex) (c : ℝ)
    (h : constantBase stack c) : constantBase (insertVertex stack v) c := by
  induction stack with
  | nil => exact h.elim
  | cons b tail ih =>
    cases tail with
    | nil => simpa [insertVertex, constantBase] using h
    | cons a rest =>
      rw [insertVertex]
      split_ifs with hp
      · exact ih h
      · exact h

theorem scanHull_constantBase (points stack : List Vertex) (c : ℝ)
    (h : constantBase stack c) : constantBase (scanHull points stack) c := by
  induction points generalizing stack with
  | nil => exact h
  | cons v rest ih => exact ih _ (insertVertex_constantBase stack v c h)

theorem vertexEnvelope_eq_envelope (b : Vertex) (tail : List Vertex) (c t : ℝ)
    (h : constantBase (b::tail) c) :
    vertexEnvelope (b::tail) t = envelope c (b::tail) t := by
  induction tail generalizing b with
  | nil =>
    have hb : b = (0,c) := h
    simp [vertexEnvelope, envelope, lineValue, hb]
  | cons a rest ih =>
    change max (lineValue b t) (vertexEnvelope (a::rest) t) =
      max (lineValue b t) (envelope c (a::rest) t)
    rw [ih a h]

theorem envelope_max_base (vertices : List Vertex) (l r t : ℝ) :
    envelope (max l r) vertices t = max l (envelope r vertices t) := by
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    change max (lineValue v t) (envelope (max l r) rest t) =
      max l (max (lineValue v t) (envelope r rest t))
    rw [ih, max_left_comm]

theorem scanHull_envelope (points stack : List Vertex) (base t : ℝ) :
    envelope base (scanHull points stack) t = envelope (envelope base stack t) points t := by
  induction points generalizing stack with
  | nil => rfl
  | cons v rest ih =>
    rw [scanHull, ih, insertVertex_envelope, envelope_max_base]
    rfl

theorem insertVertex_zeroBased (stack : List Vertex) (v : Vertex) (h : zeroBased stack) :
    zeroBased (insertVertex stack v) := by
  induction stack with
  | nil => exact h.elim
  | cons b tail ih =>
    cases tail with
    | nil => simpa [insertVertex, zeroBased] using h
    | cons a rest =>
      rw [insertVertex]
      split_ifs with hp
      · exact ih h
      · exact h

/-- The scan itself derives the ordered convex stack invariant from an
    ascending input list and a separated initial stack. These are natural
    index order conditions; no root or hull-graph certificate is assumed. -/
theorem scanHull_good (points stack : List Vertex)
    (hPoints : points.Pairwise (fun a b => a.1 < b.1))
    (hOrder : stack.Pairwise (fun b a => a.1 < b.1))
    (hHull : strictHull stack) (hZero : zeroBased stack)
    (hSeparate : ∀ v ∈ points, ∀ a ∈ stack, a.1 < v.1) :
    (scanHull points stack).Pairwise (fun b a => a.1 < b.1) ∧
      strictHull (scanHull points stack) ∧ zeroBased (scanHull points stack) := by
  induction points generalizing stack with
  | nil => exact ⟨hOrder,hHull,hZero⟩
  | cons v rest ih =>
    have hAbove : ∀ a ∈ stack, a.1 < v.1 := hSeparate v (by simp)
    have hSep : ∀ w ∈ rest, ∀ a ∈ insertVertex stack v, a.1 < w.1 := by
      intro w hw a ha
      rcases insertVertex_member stack v a ha with hNew | hOld
      · subst a
        exact (List.pairwise_cons.mp hPoints).1 w hw
      · exact hSeparate w (List.mem_cons_of_mem v hw) a hOld
    exact ih _ hPoints.tail (insertVertex_ordered stack v hOrder hAbove)
      (insertVertex_strictHull stack v hOrder hHull hAbove) (insertVertex_zeroBased stack v hZero) hSep

end NLAHullScanRefinement

end
