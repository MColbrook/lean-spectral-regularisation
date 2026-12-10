module

/- The actual filled arrays equal endpoints of one monotone estimate list.
   The ghost list is read from the computed hull's exact multiplicity list;
   it is neither sorted by the RAM nor supplied as a matching certificate. -/
public import SpectralRegularisation.Implementation.ComputedHullArrayEnclosureWork

@[expose] public section

noncomputable section
namespace NLAComputedHullArraySpecification
open Polynomial NLAUpperHullGeometry NLAUpperHullHinge NLAHullWordStack
open NLAHullIndexShift NLAShiftedHullRadius NLACoefficientHull NLAHullBreakIndex
open NLAHullEdgeIndex NLAMahlerTropicalBand NLACoefficientRootRadius
open NLACoefficientHullAscendingRadius NLAHullRadiusArrayLoop NLAHullEstimateAnalytic
open NLAComputedHullArrayValid NLAComputedHullBoundaries NLAFilledHullArrayValues
open NLAHullEdgeRadiusMachine NLARootRadiusEndpoints

theorem word_edge_estimate_matches {n N : ℕ} (hN : 0 < N) (p : ℂ[X]) (k : ℕ)
    (x : Fin n → ℝ) (hList : List.ofFn x = breaksAscending (coefficientHull p))
    (above : List WordVertex) (b a : WordVertex) (rest : List WordVertex)
    (hHull : (above++b::a::rest).map toLogVertex = (coefficientHull p).map (shift k))
    (haPos : 0 < a.2) (hbPos : 0 < b.2) (hLower : k ≤ a.1)
    (j : Fin n) (ha : a.1 ≤ k+j.val) (hb : k+j.val < b.1) :
    estimate a b N = Real.exp (x j/(N : ℝ)) := by
  have hQ := hull_unshift p k (above++b::a::rest) hHull
  have hHead : coefficientHull p = (above.map toLogVertex).map (unshift k)++
      unshift k (toLogVertex b)::unshift k (toLogVertex a)::(rest.map toLogVertex).map (unshift k) := by
    simpa only [List.map_append,List.map_cons] using hQ.symm
  have hOrder := (coefficientHull_good p).1
  have hZero := (coefficientHull_good p).2.2
  rw [hHead] at hOrder hZero
  have hRead : (List.ofFn x)[j.val]? = some (x j) := by simp
  rw [hList,hHead] at hRead
  have hLookup := edge_block_lookup ((above.map toLogVertex).map (unshift k))
    (unshift k (toLogVertex b)) (unshift k (toLogVertex a))
    ((rest.map toLogVertex).map (unshift k)) hOrder hZero j.val
    (by change a.1-k ≤ j.val;omega) (by change j.val < b.1-k;omega)
  have hx := Option.some.inj (hRead.symm.trans hLookup)
  rw [edgeBreak_unshift k (toLogVertex a) (toLogVertex b) hLower (by change k ≤ b.1;omega)] at hx
  rw [estimate_edge_formula a b N haPos hbPos (by omega) hN]
  exact congrArg (fun t : ℝ => Real.exp (t/(N : ℝ))) hx.symm

theorem filledHull_source_values (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 2^38*c.m^3 ≤ c.N)
    (n k : ℕ) (hDimension : k+n = c.m) (leading : ℂ) (hc : leading ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (stack : List WordVertex)
    (hHull : stack.map toLogVertex = (coefficientHull (rootProduct leading (fun j => z j^c.N))).map (shift k))
    (hPositive : ∀ v ∈ stack, 0 < v.2)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) (memory : ℕ → ℝ) :
    ∃ q : Fin n → ℝ, Monotone q ∧ (∀ j, 0 < q j ∧ q j ≤ 64) ∧
      ∀ j, q j/(1+NLARootRadiusNumerics.relativeRadiusError c.m) ≤ ‖z j‖ ∧
        ‖z j‖ ≤ q j*(1+NLARootRadiusNumerics.relativeRadiusError c.m) ∧
        filledHull memory c stack (c.leftBase+(k+j.val)) = (endpoints c.m c.B (q j)).1 ∧
        filledHull memory c stack (c.rightBase+(k+j.val)) = (endpoints c.m c.B (q j)).2 := by
  obtain ⟨offset,x,hx,hList,hGraph,hMonotone,hBounds⟩ :=
    computed_ascending_relative_radii (by omega : n ≤ c.m) hm hN leading hc z hz hRootOrder
  let q : Fin n → ℝ := fun j => Real.exp (x j/(c.N : ℝ))
  refine ⟨q,hMonotone,?_,?_⟩
  · intro j
    exact ⟨Real.exp_pos _,relative_estimate_cap hm _ _ (hBounds j).1 (hRootCap j)⟩
  · intro j
    have hValid := computed_hull_valid c hm hN n k hDimension leading hc z hz hRootOrder hRootCap
      stack hHull hPositive
    have hBottom := computed_hull_endsAt _ k stack hHull
    obtain ⟨b,tail,hHead,hDegree⟩ := computed_hull_head _
      (rootProduct_constant_ne_zero leading hc _ (fun j => pow_ne_zero c.N (hz j))) k stack hHull
    rw [rootProduct_natDegree leading hc] at hDegree
    obtain ⟨above,right,left,rest,hListFull,hL,hR,hLeftValue,hRightValue⟩ :=
      filledHull_values c k (k+j.val) hSeparate (by omega) tail b memory
        (hHead ▸ hValid) (hHead ▸ hBottom) (by omega)
    have hFull : stack = above++right::left::rest := hHead.trans hListFull
    have hLeftMem : left ∈ stack := by rw [hFull];simp
    have hRightMem : right ∈ stack := by rw [hFull];simp
    have hLower := (shifted_word_index_bounds _ k stack hHull left hLeftMem).1
    have hMatch := word_edge_estimate_matches (by have h : 0 < c.N := lt_of_lt_of_le (by positivity) hN;exact h)
      _ k x hList above right left rest (by rw [←hFull];exact hHull)
      (hPositive left hLeftMem) (hPositive right hRightMem) hLower j hL hR
    rw [←hHead,hMatch] at hLeftValue hRightValue
    exact ⟨(hBounds j).1,(hBounds j).2,hLeftValue,hRightValue⟩

end NLAComputedHullArraySpecification
end
