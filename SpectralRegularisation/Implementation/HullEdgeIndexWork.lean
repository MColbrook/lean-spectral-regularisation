module

/- Every actual hull edge, including interior edges, occupies its exact
   ascending index interval. Reuses HullBreakIndexWork's checked top block. -/
public import SpectralRegularisation.Implementation.HullBreakIndexWork

@[expose] public section

noncomputable section
namespace NLAHullEdgeIndex
open NLAUpperHullGeometry NLAUpperHullHinge NLAHullBreakIndex

theorem prefix_preserves_lookup (c b : Vertex) (rest : List Vertex)
    (hOrder : (c::b::rest).Pairwise (fun b a => a.1 < b.1))
    (hZero : zeroBased (c::b::rest)) (i : ℕ) (hi : i < b.1) :
    (breaksAscending (c::b::rest))[i]? = (breaksAscending (b::rest))[i]? := by
  have hLength := hullBreaks_length b rest hOrder.tail hZero
  rw [breaksAscending,hullBreaks,List.reverse_append,List.reverse_replicate]
  rw [List.getElem?_append_left (by simpa only [List.length_reverse,hLength] using hi)]
  rfl

/-- No edge location or multiplicity matching is assumed. The prefix can
    contain all larger hull vertices. -/
theorem edge_block_lookup (above : List Vertex) (b a : Vertex) (rest : List Vertex)
    (hOrder : (above++b::a::rest).Pairwise (fun b a => a.1 < b.1))
    (hZero : zeroBased (above++b::a::rest)) (i : ℕ) (ha : a.1 ≤ i) (hb : i < b.1) :
    (breaksAscending (above++b::a::rest))[i]? = some (edgeBreak a b) := by
  induction above with
  | nil => exact top_block_lookup b a rest hOrder hZero i ha hb
  | cons c above ih =>
    cases above with
    | nil =>
      rw [List.cons_append,List.nil_append] at hOrder hZero ⊢
      rw [prefix_preserves_lookup c b (a::rest) hOrder hZero i hb]
      exact top_block_lookup b a rest hOrder.tail hZero i ha hb
    | cons d above =>
      have hTail : (d::above++b::a::rest).Pairwise (fun b a => a.1 < b.1) := hOrder.tail
      have hBD : b.1 < d.1 := (List.pairwise_cons.mp hTail).1 b (by simp)
      change (breaksAscending (c::d::(above++b::a::rest)))[i]? = _
      rw [prefix_preserves_lookup c d (above++b::a::rest) hOrder hZero i (lt_trans hb hBD)]
      exact ih hTail hZero

end NLAHullEdgeIndex
end
