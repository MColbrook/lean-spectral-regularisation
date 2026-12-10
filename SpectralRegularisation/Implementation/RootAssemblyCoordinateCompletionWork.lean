module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

@[expose] public section

namespace NLARootAssemblyCoordinateCompletion

open scoped BigOperators
open Set

/-- If fewer than n independent columns have been accepted, at least one
standard coordinate column lies outside their span. -/
theorem coordinate_outside {n p : ℕ} (f : Fin p → EuclideanSpace ℂ (Fin n))
    (hf : LinearIndependent ℂ f) (hp : p < n) :
    ∃ k : Fin n, EuclideanSpace.single k (1:ℂ) ∉ Submodule.span ℂ (Set.range f) := by
  classical
  by_contra! hfull
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have hle : Submodule.span ℂ (Set.range b) ≤ Submodule.span ℂ (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa [b] using hfull i
  rw [b.span_eq] at hle
  have ht : Submodule.span ℂ (Set.range f) = ⊤ := top_unique hle
  have hdim := finrank_span_eq_card hf
  rw [ht] at hdim
  simp at hdim
  omega

/-- A rigorous coordinate completion, appending a standard column outside
the existing span until the matrix is square. The original prefix is
preserved in its original order. -/
theorem complete_standard {n p : ℕ} (hp : p ≤ n) (f : Fin p → EuclideanSpace ℂ (Fin n))
    (hf : LinearIndependent ℂ f) :
    ∃ g : Fin n → EuclideanSpace ℂ (Fin n), LinearIndependent ℂ g ∧
      (∀ i : Fin p, g (Fin.castLE hp i) = f i) ∧
      (∀ j : Fin n, p ≤ j.val → ∃ k : Fin n, g j = EuclideanSpace.single k (1:ℂ)) := by
  classical
  by_cases h : p = n
  · subst p
    exact ⟨f,hf,fun i => rfl,fun j hj => False.elim (by have := j.isLt; omega)⟩
  have hlt : p < n := by omega
  obtain ⟨k,hk⟩ := coordinate_outside f hf hlt
  let f' : Fin (p+1) → EuclideanSpace ℂ (Fin n) := Fin.snoc f (EuclideanSpace.single k (1:ℂ))
  have hf' : LinearIndependent ℂ f' := linearIndependent_finSnoc.mpr ⟨hf,hk⟩
  obtain ⟨g,hg,hfirst,hlast⟩ := complete_standard (Nat.succ_le_of_lt hlt) f' hf'
  refine ⟨g,hg,?_,?_⟩
  · intro i
    have eq : Fin.castLE hp i = Fin.castLE (Nat.succ_le_of_lt hlt) i.castSucc := Fin.ext rfl
    rw [eq,hfirst]
    simp [f']
  · intro j hj
    by_cases e : j.val = p
    · refine ⟨k,?_⟩
      have eq : j = Fin.castLE (Nat.succ_le_of_lt hlt) (Fin.last p) := Fin.ext e
      rw [eq,hfirst]
      simp [f']
    · exact hlast j (by omega)
termination_by n-p

end NLARootAssemblyCoordinateCompletion
