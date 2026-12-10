module

/- Read physical hull-edge intervals after the zero prefix. Index subtraction
   and exp/log here are ghost mathematical interpretation, never instructions.
   Reuses the exact unshifted edge/root correspondence and horizontal-shift
   invariance; the original parent dimension controls rho and dyadic power. -/
public import SpectralRegularisation.Implementation.CoefficientHullEdgeRadiusWork
public import SpectralRegularisation.Implementation.HullIndexShiftWork

@[expose] public section

noncomputable section
namespace NLAShiftedHullRadius
open Polynomial NLAUpperHullGeometry NLAHullWordStack NLAHullIndexShift
open NLACoefficientHullEdgeRadius NLAMahlerTropicalBand NLARootRadiusNumerics

def unshift (k : ℕ) (v : ℕ × ℝ) : ℕ × ℝ := (v.1-k,v.2)

theorem unshift_shift (k : ℕ) (v : ℕ × ℝ) : unshift k (shift k v) = v := by
  simp [unshift,shift]

theorem shift_unshift (k : ℕ) (v : ℕ × ℝ) (hv : k ≤ v.1) : shift k (unshift k v) = v := by
  apply Prod.ext
  · dsimp [shift,unshift];omega
  · rfl

theorem edgeBreak_unshift (k : ℕ) (a b : Vertex) (ha : k ≤ a.1) (hb : k ≤ b.1) :
    edgeBreak (unshift k a) (unshift k b) = edgeBreak a b := by
  have h := edgeBreak_shift k (unshift k a) (unshift k b)
  rw [shift_unshift k a ha,shift_unshift k b hb] at h
  exact h.symm

theorem map_unshift_shift (k : ℕ) (vertices : List Vertex) :
    (vertices.map (shift k)).map (unshift k) = vertices := by
  simp [List.map_map,Function.comp_def,unshift_shift]

theorem toLogVertex_unshift (k : ℕ) (v : WordVertex) :
    toLogVertex (unshift k v) = unshift k (toLogVertex v) := rfl

theorem hull_unshift (p : ℂ[X]) (k : ℕ) (vertices : List WordVertex)
    (hHull : vertices.map toLogVertex = (NLACoefficientHull.coefficientHull p).map (shift k)) :
    (vertices.map toLogVertex).map (unshift k) = NLACoefficientHull.coefficientHull p := by
  rw [hHull,map_unshift_shift]

/-- Each physical edge index block [a.index,b.index) is matched to all
    nonzero root indices j with a.index<=k+j<b.index. -/
theorem computed_shifted_edge_relative {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖))
    (k : ℕ) (above : List WordVertex) (b a : WordVertex) (rest : List WordVertex)
    (hHull : (above++b::a::rest).map toLogVertex =
      (NLACoefficientHull.coefficientHull (rootProduct c (fun j => z j^N))).map (shift k))
    (hLower : k ≤ a.1) (j : Fin n) (ha : a.1 ≤ k+j.val) (hb : k+j.val < b.1) :
    Real.exp (edgeBreak (toLogVertex a) (toLogVertex b)/(N : ℝ))/(1+relativeRadiusError m) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (edgeBreak (toLogVertex a) (toLogVertex b)/(N : ℝ))*(1+relativeRadiusError m) := by
  have hQ := hull_unshift (rootProduct c (fun j => z j^N)) k (above++b::a::rest) hHull
  have hHead : NLACoefficientHull.coefficientHull (rootProduct c (fun j => z j^N)) =
      (above.map toLogVertex).map (unshift k)++unshift k (toLogVertex b)::
        unshift k (toLogVertex a)::(rest.map toLogVertex).map (unshift k) := by
    simpa only [List.map_append,List.map_cons] using hQ.symm
  have h := computed_edge_relative hnm hm hN c hc z hz hRootOrder
    ((above.map toLogVertex).map (unshift k)) (unshift k (toLogVertex b))
    (unshift k (toLogVertex a)) ((rest.map toLogVertex).map (unshift k)) hHead j
    (by change a.1-k ≤ j.val;omega) (by change j.val < b.1-k;omega)
  rw [edgeBreak_unshift k (toLogVertex a) (toLogVertex b) hLower (by change k ≤ b.1;omega)] at h
  exact h

end NLAShiftedHullRadius
end
