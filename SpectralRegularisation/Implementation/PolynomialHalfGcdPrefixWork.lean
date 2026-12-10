module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdLeadingWork

@[expose] public section

/-! Exact composition of computed Euclidean degree-cut prefixes. This
supports a balanced implementation's reference-correctness proof; it
does not assert a fast reference execution or a machine controller. -/

noncomputable section

namespace NLAPolynomialHalfGcdPrefix

open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLeading

variable {K : Type*} [Field K]

theorem compose_assoc (S T U : Transform K) :
    compose (compose S T) U = compose S (compose T U) := by
  apply Transform.ext <;> dsimp [compose] <;> ring

theorem compose_identity_left (T : Transform K) : compose identity T = T := by
  apply Transform.ext <;> simp [compose,identity]

theorem compose_identity_right (T : Transform K) : compose T identity = T := by
  apply Transform.ext <;> simp [compose,identity]

theorem stop_iff_degree_lt (cut : ℕ) (g : K[X]) :
    (g = 0 ∨ g.natDegree < cut) ↔ g.degree < (cut : WithBot ℕ) := by
  constructor
  · rintro (rfl|h)
    · simp
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      rw [degree_eq_natDegree hg] at h
      exact_mod_cast h

theorem partialTransform_of_degree_lt (cut : ℕ) (f g : K[X])
    (h : g.degree < (cut : WithBot ℕ)) : partialTransform cut f g = identity := by
  classical
  have hs := (stop_iff_degree_lt cut g).mpr h
  rw [partialTransform]
  simp only [dite_eq_left hs]

theorem partialTransform_prefix (small big : ℕ) (hOrder : small ≤ big) (f g : K[X]) :
    partialTransform small f g =
      compose
        (partialTransform small (act (partialTransform big f g) f g).1
          (act (partialTransform big f g) f g).2)
        (partialTransform big f g) := by
  classical
  by_cases hBig : g = 0 ∨ g.natDegree < big
  · have ht : partialTransform big f g = identity := by rw [partialTransform]; simp only [dite_eq_left hBig]
    rw [ht,act_identity,compose_identity_right]
  · have hSmall : ¬ (g = 0 ∨ g.natDegree < small) := by
      rintro (hg|hDegree)
      · exact hBig (Or.inl hg)
      · exact hBig (Or.inr (hDegree.trans_le hOrder))
    have htBig : partialTransform big f g = compose (partialTransform big g (f%g)) (step (f/g)) := by
      rw [partialTransform]
      simp only [dite_eq_right hBig]
    have htSmall : partialTransform small f g = compose (partialTransform small g (f%g)) (step (f/g)) := by
      rw [partialTransform]
      simp only [dite_eq_right hSmall]
    rw [htBig,act_compose,act_division_step,htSmall]
    rw [partialTransform_prefix small big hOrder g (f%g),compose_assoc]
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply hBig; exact Or.inl hg)

end NLAPolynomialHalfGcdPrefix

end
