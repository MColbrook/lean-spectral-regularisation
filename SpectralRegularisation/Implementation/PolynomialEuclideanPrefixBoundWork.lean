module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdLeadingWork

@[expose] public section

/-! Derived degree bounds for the actual Euclidean step after a valid
degree-cut prefix. These justify cropping the ordinary composed matrix
back to the parent's coefficient capacity. No matrix-size certificate is
substituted for the valid-prefix hypothesis. -/

noncomputable section
namespace NLAPolynomialEuclideanPrefixBound

open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
open NLAPolynomialResultantEuclid
variable {K : Type*} [Field K]

theorem step_prefix_bounded (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (act (partialTransform cut f g) f g).2 ≠ 0) :
    let T := partialTransform cut f g
    let C := (act T f g).1
    let D := (act T f g).2
    Bounded f.natDegree (compose (step (C/D)) T) := by
  dsimp only
  have prefixBound := partialTransform_degree_bound cut f g hOrder
  have division := bounded_division_step (act (partialTransform cut f g) f g).1
    (act (partialTransform cut f g) f g).2 hD
  have composed := bounded_compose _ _ _ _ division prefixBound
  apply composed.mono
  have first := partial_first_natDegree_le cut f g hOrder
  omega

theorem step_prefix_support (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (act (partialTransform cut f g) f g).2 ≠ 0) :
    let T := partialTransform cut f g
    let U := compose (step ((act T f g).1/(act T f g).2)) T
    U.a.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) ∧
      U.b.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) ∧
      U.c.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) ∧
      U.d.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
  have bound := step_prefix_bounded cut f g hOrder hD
  dsimp only at bound ⊢
  have successor : (f.natDegree : WithBot ℕ) < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast Nat.lt_succ_self f.natDegree
  exact ⟨bound.1.trans_lt successor,bound.2.1.trans_lt successor,
    bound.2.2.1.trans_lt successor,bound.2.2.2.trans_lt successor⟩

theorem prefix_quotient_support (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (act (partialTransform cut f g) f g).2 ≠ 0) :
    let T := partialTransform cut f g
    ((act T f g).1/(act T f g).2).degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
  dsimp only
  have first := partial_first_natDegree_le cut f g hOrder
  have quotient : ((act (partialTransform cut f g) f g).1/(act (partialTransform cut f g) f g).2).natDegree ≤ f.natDegree := by
    rw [field_quotient_natDegree _ _ hD]
    omega
  calc
    _ ≤ (((act (partialTransform cut f g) f g).1/(act (partialTransform cut f g) f g).2).natDegree : WithBot ℕ) := degree_le_natDegree
    _ ≤ (f.natDegree : WithBot ℕ) := by exact_mod_cast quotient
    _ < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self f.natDegree

theorem step_compose_determinant (q : K[X]) (T : Transform K) :
    determinant (compose (step q) T) = -determinant T := by
  rw [determinant_compose,determinant_step]
  ring

end NLAPolynomialEuclideanPrefixBound
end
