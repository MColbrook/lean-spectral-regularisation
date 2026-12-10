module

public import SpectralRegularisation.Implementation.PolynomialBalancedResultantWork
public import SpectralRegularisation.Implementation.PolynomialEuclideanPrefixBoundWork

@[expose] public section

/-! Algebra and strict size progress for an outer full-GCD round: an
actual half-degree chain followed, when needed, by one Euclidean step.
The future ordinary-array controller must still execute these operations. -/

noncomputable section
namespace NLAPolynomialFullGcdStep
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLeading
open NLAPolynomialHalfGcdPrefix NLAPolynomialResultantPrefix
variable {K : Type*} [Field K]

def halfTransform (f g : K[X]) : Transform K := partialTransform ((f.natDegree+1)/2) f g
def halfPair (f g : K[X]) : K[X] × K[X] := act (halfTransform f g) f g
def continuedTransform (f g : K[X]) : Transform K :=
  compose (step ((halfPair f g).1/(halfPair f g).2)) (halfTransform f g)
def continuedPair (f g : K[X]) : K[X] × K[X] := ((halfPair f g).2,(halfPair f g).1%(halfPair f g).2)

theorem half_second_stops (f g : K[X]) :
    (halfPair f g).2 = 0 ∨ (halfPair f g).2.natDegree < (f.natDegree+1)/2 :=
  partialTransform_stops _ f g

theorem half_first_nonzero (f g : K[X]) (hf : f ≠ 0) : (halfPair f g).1 ≠ 0 :=
  partial_first_ne_zero _ f g hf

theorem continued_size_half (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    (continuedPair f g).1.natDegree+1 ≤ (f.natDegree+1)/2 := by
  have h := (half_second_stops f g).resolve_left hd
  exact h

theorem continued_size_lt (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    (continuedPair f g).1.natDegree < f.natDegree := by
  have h := continued_size_half f g hd
  omega

theorem continued_first_nonzero (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    (continuedPair f g).1 ≠ 0 := hd

theorem continued_degree_order (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    (continuedPair f g).2.natDegree ≤ (continuedPair f g).1.natDegree :=
  NLAPolynomialHalfGcdBounds.remainder_natDegree_le_divisor _ _ hd

theorem continued_act (f g : K[X]) : act (continuedTransform f g) f g = continuedPair f g := by
  unfold continuedTransform continuedPair
  rw [act_compose]
  exact act_division_step _ _

theorem full_transform_continues (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    partialTransform 0 f g =
      compose (partialTransform 0 (continuedPair f g).1 (continuedPair f g).2) (continuedTransform f g) := by
  classical
  have chain := partialTransform_prefix 0 ((f.natDegree+1)/2) (Nat.zero_le _) f g
  change partialTransform 0 f g = compose (partialTransform 0 (halfPair f g).1 (halfPair f g).2) (halfTransform f g) at chain
  have hstop : ¬ ((halfPair f g).2 = 0 ∨ (halfPair f g).2.natDegree < 0) := by simpa using hd
  have division : partialTransform 0 (halfPair f g).1 (halfPair f g).2 =
      compose (partialTransform 0 (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2))
        (step ((halfPair f g).1/(halfPair f g).2)) := by
    rw [partialTransform]
    exact dite_eq_right hstop
  rw [division] at chain
  exact chain.trans (compose_assoc _ _ _)

theorem full_transform_stops (f g : K[X]) (hd : (halfPair f g).2 = 0) :
    partialTransform 0 f g = halfTransform f g := by
  classical
  have chain := partialTransform_prefix 0 ((f.natDegree+1)/2) (Nat.zero_le _) f g
  change partialTransform 0 f g = compose (partialTransform 0 (halfPair f g).1 (halfPair f g).2) (halfTransform f g) at chain
  have stop : partialTransform 0 (halfPair f g).1 0 = identity :=
    partialTransform_of_degree_lt 0 _ 0 (by simp)
  rw [hd,stop,compose_identity_left] at chain
  exact chain

theorem full_weight_continues (f g : K[X]) (hd : (halfPair f g).2 ≠ 0) :
    prefixWeight 0 f g = prefixWeight ((f.natDegree+1)/2) f g*
      ((-1)^((halfPair f g).1.natDegree*(halfPair f g).2.natDegree)*
       (halfPair f g).2.leadingCoeff^(halfPair f g).1.natDegree/
       (halfPair f g).1.leadingCoeff^(halfPair f g).2.natDegree)*
      prefixWeight 0 (continuedPair f g).1 (continuedPair f g).2 := by
  classical
  have chain := prefixWeight_composition 0 ((f.natDegree+1)/2) (Nat.zero_le _) f g
  change prefixWeight 0 f g = prefixWeight ((f.natDegree+1)/2) f g*
    prefixWeight 0 (halfPair f g).1 (halfPair f g).2 at chain
  have hstop : ¬ ((halfPair f g).2 = 0 ∨ (halfPair f g).2.natDegree < 0) := by simpa using hd
  have division : prefixWeight 0 (halfPair f g).1 (halfPair f g).2 =
      ((-1)^((halfPair f g).1.natDegree*(halfPair f g).2.natDegree)*
       (halfPair f g).2.leadingCoeff^(halfPair f g).1.natDegree/
       (halfPair f g).1.leadingCoeff^(halfPair f g).2.natDegree)*
      prefixWeight 0 (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) := by
    rw [prefixWeight]
    exact dite_eq_right hstop
  rw [division] at chain
  simpa only [continuedPair,mul_assoc] using chain

theorem full_weight_stops (f g : K[X]) (hd : (halfPair f g).2 = 0) :
    prefixWeight 0 f g = prefixWeight ((f.natDegree+1)/2) f g := by
  classical
  have chain := prefixWeight_composition 0 ((f.natDegree+1)/2) (Nat.zero_le _) f g
  change prefixWeight 0 f g = prefixWeight ((f.natDegree+1)/2) f g*
    prefixWeight 0 (halfPair f g).1 (halfPair f g).2 at chain
  have stop : prefixWeight 0 (halfPair f g).1 0 = 1 :=
    prefixWeight_of_degree_lt 0 _ 0 (by simp)
  rw [hd,stop,mul_one] at chain
  exact chain

theorem full_second_zero (f g : K[X]) : (act (partialTransform 0 f g) f g).2 = 0 :=
  (partialTransform_stops 0 f g).resolve_right (Nat.not_lt_zero _)

end NLAPolynomialFullGcdStep
end
