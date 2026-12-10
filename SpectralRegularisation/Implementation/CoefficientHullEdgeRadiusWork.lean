module

/- Actual full-hull edge intervals, retaining all width multiplicities.
   Reuses the exact ordered certificate and the checked arbitrary-prefix
   hull lookup; the machine never receives a matching of roots to edges. -/
public import SpectralRegularisation.Implementation.CoefficientHullAscendingRadiusWork
public import SpectralRegularisation.Implementation.HullEdgeIndexWork

@[expose] public section

noncomputable section
namespace NLACoefficientHullEdgeRadius
open Polynomial NLAMahlerTropicalBand NLATropicalRadiusComparison
open NLATropicalRootCertificate NLACoefficientHull NLARootRadiusNumerics
open NLAUpperHullGeometry NLAUpperHullHinge NLAHullBreakIndex
open NLACoefficientHullAscendingRadius NLAHullEdgeIndex

theorem computed_edge_relative {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖))
    (above : List Vertex) (b a : Vertex) (rest : List Vertex)
    (hHull : coefficientHull (rootProduct c (fun j => z j^N)) = above++b::a::rest)
    (j : Fin n) (ha : a.1 ≤ j.val) (hb : j.val < b.1) :
    Real.exp (edgeBreak a b/(N : ℝ))/(1+relativeRadiusError m) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (edgeBreak a b/(N : ℝ))*(1+relativeRadiusError m) := by
  obtain ⟨v,x,_hx,hList,_hGraph,_hMono,hBounds⟩ :=
    computed_ascending_relative_radii hnm hm hN c hc z hz hRootOrder
  have hOrder : (above++b::a::rest).Pairwise (fun b a => a.1 < b.1) := by
    simpa only [hHull] using (coefficientHull_good (rootProduct c (fun j => z j^N))).1
  have hZero : zeroBased (above++b::a::rest) := by
    simpa only [hHull] using (coefficientHull_good (rootProduct c (fun j => z j^N))).2.2
  have hRead : (List.ofFn x)[j.val]? = some (x j) := by simp
  rw [hList,hHull] at hRead
  have hLookup := edge_block_lookup above b a rest hOrder hZero j.val ha hb
  have hx : x j = edgeBreak a b := Option.some.inj (hRead.symm.trans hLookup)
  simpa only [hx] using hBounds j

end NLACoefficientHullEdgeRadius
end
