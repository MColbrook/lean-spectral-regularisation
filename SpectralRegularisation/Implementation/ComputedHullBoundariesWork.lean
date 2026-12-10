module

/- Identify the actual stored hull's first and last indices. These are ghost
   facts about the computed coefficient hull, never supplied machine data. -/
public import SpectralRegularisation.Implementation.ComputedHullArrayValidWork
public import SpectralRegularisation.Implementation.FilledHullArrayValuesWork

@[expose] public section

noncomputable section
namespace NLAComputedHullBoundaries
open Polynomial NLAUpperHullGeometry NLAUpperHullHinge NLAHullWordStack NLAHullIndexShift
open NLACoefficientHull NLAFilledHullArrayValues NLACoefficientRootRadius

def VertexEndsAt (k : ℕ) : List Vertex → Prop
  | [] => False
  | [a] => a.1 = k
  | _::a::rest => VertexEndsAt k (a::rest)

theorem endsAt_toLog (k : ℕ) (vertices : List WordVertex) :
    VertexEndsAt k (vertices.map toLogVertex) ↔ EndsAt k vertices := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail => exact ih

theorem endsAt_shift (k : ℕ) (vertices : List Vertex) :
    zeroBased vertices → VertexEndsAt k (vertices.map (shift k)) := by
  induction vertices with
  | nil => intro h;exact h
  | cons a rest ih =>
    cases rest with
    | nil => intro h;change a.1 = 0 at h;simpa [VertexEndsAt,shift,h]
    | cons b tail => exact ih

theorem computed_hull_endsAt (p : ℂ[X]) (k : ℕ) (vertices : List WordVertex)
    (hHull : vertices.map toLogVertex = (coefficientHull p).map (shift k)) :
    EndsAt k vertices := by
  apply (endsAt_toLog k vertices).mp
  rw [hHull]
  exact endsAt_shift k _ (coefficientHull_good p).2.2

theorem computed_hull_head (p : ℂ[X]) (hp0 : p.coeff 0 ≠ 0)
    (k : ℕ) (vertices : List WordVertex)
    (hHull : vertices.map toLogVertex = (coefficientHull p).map (shift k)) :
    ∃ b tail, vertices = b::tail ∧ b.1 = k+p.natDegree := by
  obtain ⟨v,rest,hHead,hDegree,_hLength,_hGraph⟩ := coefficientHull_hinge_identity p hp0
  rw [hHead] at hHull
  cases vertices with
  | nil => simp at hHull
  | cons b tail =>
    have hEq := (List.cons.inj hHull).1
    have hi := congrArg Prod.fst hEq
    change b.1 = k+v.1 at hi
    exact ⟨b,tail,rfl,by rw [hi,hDegree]⟩

end NLAComputedHullBoundaries
end
