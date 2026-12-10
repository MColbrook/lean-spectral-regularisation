module

/- Derive every scalar-enclosure safety condition from the actual computed
   shifted hull and the roots' source domain. No Valid/cap/edge matching
   certificate is supplied to the eventual machine endpoint. -/
public import SpectralRegularisation.Implementation.HullEstimateAnalyticWork
public import SpectralRegularisation.Implementation.HullRadiusArrayLoopWork

@[expose] public section

noncomputable section
namespace NLAComputedHullArrayValid
open Polynomial NLAUpperHullGeometry NLAHullWordStack NLAHullIndexShift
open NLACoefficientHull NLACoefficientRootRadius NLAMahlerTropicalBand
open NLAHullRadiusArrayLoop NLAHullEstimateAnalytic

theorem coefficient_hull_index_le (p : ℂ[X]) (v : Vertex) (hv : v ∈ coefficientHull p) :
    v.1 ≤ p.natDegree := by
  rcases scanHull_member (coefficientPoints p) [coefficientVertex p 0] v hv with hBase|hPoint
  · have he : v = coefficientVertex p 0 := by simpa only [List.mem_singleton] using hBase
    rw [he]
    exact Nat.zero_le _
  · obtain ⟨i,_hi,hCoeff,rfl⟩ := (coefficientPoints_mem p v).mp hPoint
    exact Polynomial.le_natDegree_of_ne_zero hCoeff

theorem shifted_word_index_bounds (p : ℂ[X]) (k : ℕ) (vertices : List WordVertex)
    (hHull : vertices.map toLogVertex = (coefficientHull p).map (shift k))
    (v : WordVertex) (hv : v ∈ vertices) : k ≤ v.1 ∧ v.1 ≤ k+p.natDegree := by
  have hMap : toLogVertex v ∈ vertices.map toLogVertex := List.mem_map.mpr ⟨v,hv,rfl⟩
  rw [hHull] at hMap
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hMap
  have hIndex := congrArg Prod.fst he
  change k+w.1 = v.1 at hIndex
  have hBound := coefficient_hull_index_le p w hw
  constructor <;> omega

theorem shifted_word_order (p : ℂ[X]) (k : ℕ) (vertices : List WordVertex)
    (hHull : vertices.map toLogVertex = (coefficientHull p).map (shift k)) :
    vertices.Pairwise (fun b a => a.1 < b.1) := by
  have hMapped : (vertices.map toLogVertex).Pairwise (fun b a => a.1 < b.1) := by
    rw [hHull]
    simpa only [List.pairwise_map,shift,Nat.add_lt_add_iff_left] using (coefficientHull_good p).1
  simpa only [List.pairwise_map,toLogVertex] using hMapped

theorem computed_hull_valid (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 2^38*c.m^3 ≤ c.N)
    (n k : ℕ) (hDimension : k+n = c.m) (leading : ℂ) (hc : leading ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (stack : List WordVertex)
    (hHull : stack.map toLogVertex = (coefficientHull (rootProduct leading (fun j => z j^c.N))).map (shift k))
    (hPositive : ∀ v ∈ stack, 0 < v.2) : Valid c stack := by
  have hDegree := rootProduct_natDegree leading hc (fun j => z j^c.N)
  have hBounds : ∀ v ∈ stack, k ≤ v.1 ∧ v.1 ≤ k+n := by
    intro v hv
    simpa only [hDegree] using shifted_word_index_bounds _ k stack hHull v hv
  have hOrder := shifted_word_order _ k stack hHull
  have hnm : n ≤ c.m := by omega
  have hAux : ∀ rest : List WordVertex, ∀ above : List WordVertex,
      stack = above++rest → Valid c rest := by
    intro rest
    induction rest with
    | nil => intro above hEq;trivial
    | cons b tail ih =>
      intro above hEq
      have hbMem : b ∈ stack := by rw [hEq];simp
      have hbBound := hBounds b hbMem
      cases tail with
      | nil => exact ⟨hPositive b hbMem,by omega⟩
      | cons a rest =>
        have haMem : a ∈ stack := by rw [hEq];simp
        have haBound := hBounds a haMem
        have hTailOrder : (b::a::rest).Pairwise (fun b a => a.1 < b.1) := by
          have h := hOrder
          rw [hEq] at h
          exact (List.pairwise_append.mp h).2.1
        have hab : a.1 < b.1 := (List.pairwise_cons.mp hTailOrder).1 a (by simp)
        let j : Fin n := ⟨a.1-k,by omega⟩
        have hEstimate := computed_shifted_estimate_bounds hnm hm hN leading hc z hz hRootOrder hRootCap
          k above b a rest (by rw [←hEq];exact hHull) (hPositive a haMem) (hPositive b hbMem)
          haBound.1 j (by dsimp [j];omega) (by dsimp [j];omega)
        refine ⟨hPositive b hbMem,by omega,hab,hEstimate.2.2,?_⟩
        apply ih (above++[b])
        simpa only [List.append_assoc,List.singleton_append] using hEq
  exact hAux stack [] (by simp)

end NLAComputedHullArrayValid
end
