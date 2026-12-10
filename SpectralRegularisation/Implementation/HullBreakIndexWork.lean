module

/- Recover the exact ordered break values from the actual descending hull.
   This strengthens the earlier existential graph certificate with its
   explicit multiplicity list; it adds no machine sorting/log instruction. -/
public import SpectralRegularisation.Implementation.CoefficientHullWork

@[expose] public section

noncomputable section
namespace NLAHullBreakIndex
open NLAUpperHullGeometry NLAUpperHullHinge NLACoefficientHull NLATropicalRadiusComparison
open scoped BigOperators

def breaksAscending (vertices : List Vertex) : List ℝ := (hullBreaks vertices).reverse
def ascendingValues (vertices : List Vertex) : Fin (breaksAscending vertices).length → ℝ :=
  (breaksAscending vertices).get

theorem replicate_desc (n : ℕ) (a : ℝ) : (List.replicate n a).Pairwise (fun x y => y ≤ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro b hb
    rw [(List.mem_replicate.mp hb).2]

theorem hullBreaks_desc (vertices : List Vertex) (hHull : strictHull vertices) :
    (hullBreaks vertices).Pairwise (fun x y => y ≤ x) := by
  induction vertices with
  | nil => simp [hullBreaks]
  | cons b tail ih =>
    cases tail with
    | nil => simp [hullBreaks]
    | cons a rest =>
      rw [hullBreaks]
      apply List.pairwise_append.mpr
      refine ⟨replicate_desc _ _,ih (strictHull_tail b (a::rest) hHull),?_⟩
      intro x hx y hy
      rw [(List.mem_replicate.mp hx).2]
      exact hullBreaks_tail_bound b a rest hHull y hy

theorem breaksAscending_sorted (vertices : List Vertex) (hHull : strictHull vertices) :
    (breaksAscending vertices).SortedLE := by
  apply List.Pairwise.sortedLE
  simpa only [breaksAscending,List.pairwise_reverse] using hullBreaks_desc vertices hHull

theorem ascendingValues_monotone (vertices : List Vertex) (hHull : strictHull vertices) :
    Monotone (ascendingValues vertices) := by
  exact (breaksAscending_sorted vertices hHull).monotone_get

theorem ofFn_ascendingValues (vertices : List Vertex) :
    List.ofFn (ascendingValues vertices) = breaksAscending vertices := by
  apply List.ext_getElem <;> simp [ascendingValues]

theorem ascendingValues_hingeSum (vertices : List Vertex) (t : ℝ) :
    (∑ j, max t (ascendingValues vertices j)) = hingeSum (hullBreaks vertices) t := by
  change (∑ j, max t (ascendingValues vertices j)) = ((hullBreaks vertices).map (fun x => max t x)).sum
  rw [←List.sum_ofFn]
  change (List.ofFn ((fun x => max t x) ∘ ascendingValues vertices)).sum = _
  rw [←List.map_ofFn,ofFn_ascendingValues]
  exact ((List.reverse_perm (hullBreaks vertices)).map (fun x => max t x)).sum_eq

/-- The final edge occupies exactly its natural index interval, in ascending
    root order, with every width multiplicity retained. -/
theorem top_block_lookup (b a : Vertex) (rest : List Vertex)
    (hOrder : (b::a::rest).Pairwise (fun b a => a.1 < b.1)) (hZero : zeroBased (b::a::rest))
    (i : ℕ) (ha : a.1 ≤ i) (hb : i < b.1) :
    (breaksAscending (b::a::rest))[i]? = some (edgeBreak a b) := by
  have hLength := hullBreaks_length a rest hOrder.tail hZero
  rw [breaksAscending,hullBreaks,List.reverse_append,List.reverse_replicate]
  rw [List.getElem?_append_right (by simpa only [List.length_reverse,hLength] using ha)]
  simp only [List.length_reverse,hLength]
  simp [show i-a.1 < b.1-a.1 by omega]

/-- The exact actual-hull break list accompanies the graph certificate.
    Sorting in the earlier certificate can thus be replaced by reading the
    already ordered hull's reversed multiplicity list. -/
theorem coefficientHull_ascending_certificate (p : Polynomial ℂ) (hp0 : p.coeff 0 ≠ 0) :
    ∃ a : ℝ, ∃ x : Fin p.natDegree → ℝ, Monotone x ∧
      List.ofFn x = breaksAscending (coefficientHull p) ∧
      ∀ t, NLATropicalRootCertificate.logCoefficientEnvelope p t = a+hingeValue x t := by
  obtain ⟨b,tail,hHead,hDegree,hLength,hGraph⟩ := coefficientHull_hinge_identity p hp0
  have hAscLength : (breaksAscending (b::tail)).length = p.natDegree := by
    simpa only [breaksAscending,List.length_reverse] using hLength
  have hHull : strictHull (b::tail) := by simpa only [hHead] using (coefficientHull_good p).2.1
  rw [←hAscLength]
  refine ⟨b.2,ascendingValues (b::tail),ascendingValues_monotone _ hHull,?_,?_⟩
  · rw [ofFn_ascendingValues,hHead]
  · intro t
    rw [hGraph]
    congr 1
    exact (ascendingValues_hingeSum (b::tail) t).symm

end NLAHullBreakIndex
end
