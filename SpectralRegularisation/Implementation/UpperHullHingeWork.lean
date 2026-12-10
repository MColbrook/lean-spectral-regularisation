module

public import SpectralRegularisation.Implementation.UpperHullGeometryWork

@[expose] public section

noncomputable section

namespace NLAUpperHullHinge

open NLAUpperHullGeometry

/-- Descending break list; each edge is repeated its integer horizontal width. -/
def hullBreaks : List Vertex → List ℝ
  | b :: a :: rest => List.replicate (b.1-a.1) (edgeBreak a b) ++ hullBreaks (a::rest)
  | _ => []

def zeroBased : List Vertex → Prop
  | [] => False
  | [a] => a.1 = 0
  | _ :: a :: rest => zeroBased (a::rest)

def hingeSum (breaks : List ℝ) (t : ℝ) : ℝ := (breaks.map (fun x => max t x)).sum

def vertexEnvelope : List Vertex → ℝ → ℝ
  | [], _ => 0
  | [a], t => lineValue a t
  | b :: a :: rest, t => max (lineValue b t) (vertexEnvelope (a::rest) t)

theorem hullBreaks_length (b : Vertex) (tail : List Vertex)
    (hOrder : (b::tail).Pairwise (fun b a => a.1 < b.1)) (hZero : zeroBased (b::tail)) :
    (hullBreaks (b::tail)).length = b.1 := by
  induction tail generalizing b with
  | nil => simpa [hullBreaks, zeroBased] using hZero.symm
  | cons a rest ih =>
    have hTail := ih a hOrder.tail hZero
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hOrder).1 a (by simp)
    simp only [hullBreaks, List.length_append, List.length_replicate, hTail]
    omega

theorem hullBreaks_le_top (b a : Vertex) (rest : List Vertex)
    (hHull : strictHull (b::a::rest)) :
    ∀ x ∈ hullBreaks (b::a::rest), x ≤ edgeBreak a b := by
  induction rest generalizing b a with
  | nil =>
    intro x hx
    have hx' : x ∈ List.replicate (b.1-a.1) (edgeBreak a b) := by
      simpa [hullBreaks] using hx
    have : x = edgeBreak a b := (List.mem_replicate.mp hx').2
    exact this.le
  | cons c rest ih =>
    intro x hx
    rw [hullBreaks, List.mem_append] at hx
    rcases hx with hHere | hTail
    · have : x = edgeBreak a b := (List.mem_replicate.mp hHere).2
      exact this.le
    · exact (ih a c hHull.2 x hTail).trans hHull.1.le

theorem hullBreaks_tail_bound (b a : Vertex) (rest : List Vertex)
    (hHull : strictHull (b::a::rest)) :
    ∀ x ∈ hullBreaks (a::rest), x ≤ edgeBreak a b := by
  cases rest with
  | nil => simp [hullBreaks]
  | cons c rest =>
    intro x hx
    exact (hullBreaks_le_top a c rest hHull.2 x hx).trans hHull.1.le

theorem hingeSum_replicate_append (k : ℕ) (β : ℝ) (xs : List ℝ) (t : ℝ) :
    hingeSum (List.replicate k β ++ xs) t = (k : ℝ) * max t β + hingeSum xs t := by
  simp [hingeSum, List.map_append, List.sum_append, nsmul_eq_mul]

theorem hingeSum_ge_linear (xs : List ℝ) (t : ℝ) :
    (xs.length : ℝ) * t ≤ hingeSum xs t := by
  induction xs with
  | nil => simp [hingeSum]
  | cons x xs ih =>
    simp only [hingeSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at *
    linarith [le_max_left t x]

theorem hingeSum_eq_linear (xs : List ℝ) (t : ℝ) (hx : ∀ x ∈ xs, x ≤ t) :
    hingeSum xs t = (xs.length : ℝ) * t := by
  induction xs with
  | nil => simp [hingeSum]
  | cons x xs ih =>
    have h0 := hx x (by simp)
    have ht : ∀ y ∈ xs, y ≤ t := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have hTail := ih ht
    simp only [hingeSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at *
    rw [max_eq_left h0, hTail]
    ring

theorem hinge_list_edge_extension (xs : List ℝ) (β c t : ℝ) (k : ℕ)
    (hx : ∀ x ∈ xs, x ≤ β) :
    max (c + hingeSum xs t)
        (c-(k : ℝ)*β + ((xs.length : ℝ)+(k : ℝ))*t) =
      c-(k : ℝ)*β + hingeSum xs t + (k : ℝ)*max t β := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases le_total t β with ht | ht
  · have hs := hingeSum_ge_linear xs t
    have hm : c-(k : ℝ)*β + ((xs.length : ℝ)+(k : ℝ))*t ≤ c+hingeSum xs t := by
      nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
    rw [max_eq_left hm, max_eq_right ht]
    ring
  · have hs := hingeSum_eq_linear xs t (fun x hx' => (hx x hx').trans ht)
    rw [hs]
    have hm : c+(xs.length : ℝ)*t ≤ c-(k : ℝ)*β+((xs.length : ℝ)+(k : ℝ))*t := by
      nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
    rw [max_eq_right hm, max_eq_left ht]
    ring

/-- Actual hull vertices, rather than a supplied graph identity, yield the
    hinge representation with exactly n repeated breaks for final index n. -/
theorem vertexEnvelope_eq_hinges (b : Vertex) (tail : List Vertex)
    (hOrder : (b::tail).Pairwise (fun b a => a.1 < b.1))
    (hHull : strictHull (b::tail)) (hZero : zeroBased (b::tail)) (t : ℝ) :
    vertexEnvelope (b::tail) t = b.2 + hingeSum (hullBreaks (b::tail)) t := by
  induction tail generalizing b with
  | nil =>
    have hb : b.1 = 0 := hZero
    simp [vertexEnvelope, lineValue, hullBreaks, hingeSum, hb]
  | cons a rest ih =>
    have hTail := ih a hOrder.tail (strictHull_tail b (a::rest) hHull) hZero
    have hLength := hullBreaks_length a rest hOrder.tail hZero
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hOrder).1 a (by simp)
    have hCast : ((b.1-a.1 : ℕ) : ℝ) = (b.1 : ℝ)-(a.1 : ℝ) := Nat.cast_sub hab.le
    have hDiff : 0 < (b.1 : ℝ)-(a.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
    have hIntercept : a.2-((b.1-a.1 : ℕ) : ℝ)*edgeBreak a b = b.2 := by
      rw [hCast, edgeBreak]
      field_simp [hDiff.ne']
      ring
    have hIndex : (a.1 : ℝ)+((b.1-a.1 : ℕ) : ℝ) = (b.1 : ℝ) := by rw [hCast]; ring
    have hEdge := hinge_list_edge_extension (hullBreaks (a::rest)) (edgeBreak a b) a.2 t
      (b.1-a.1) (hullBreaks_tail_bound b a rest hHull)
    rw [hLength, hIntercept, hIndex] at hEdge
    simp only [vertexEnvelope, hTail, hullBreaks, hingeSum_replicate_append]
    rw [max_comm]
    dsimp only [lineValue]
    rw [hEdge]
    ring

end NLAUpperHullHinge

end
