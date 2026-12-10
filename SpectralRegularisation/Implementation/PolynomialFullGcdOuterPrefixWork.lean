module

public import SpectralRegularisation.Implementation.PolynomialFullGcdPrefixBridgeWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseBoundsWork

@[expose] public section

/-! Canonical-prefix invariant for the actual outer controller. The seven
imported prefix-transport results are reused from the independently reviewed
NLAPolynomialFullGcdPrefixBridge module; they receive no new proof credit here.
These are algebraic invariants, not execution or time assertions. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterPrefix
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdPrefix
open NLAPolynomialHalfGcdBounds NLAPolynomialFullGcdStep NLAPolynomialResultantPrefix
variable {K : Type*} [Field K]

theorem initial_prefix (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) :
    partialTransform (f.natDegree+1) f g=identity ∧
      prefixWeight (f.natDegree+1) f g=1 := by
  have hg : g.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree < f.natDegree+1 by omega))
  exact ⟨partialTransform_of_degree_lt _ _ _ hg,prefixWeight_of_degree_lt _ _ _ hg⟩

theorem terminal_prefix (cut : ℕ) (f g C D : K[X]) (R : Transform K)
    (hR : R=partialTransform cut f g) (hPair : act R f g=(C,D))
    (hStop : (halfPair C D).2=0) :
    compose (halfTransform C D) R=partialTransform 0 f g := by
  have chain:=partialTransform_prefix 0 cut (Nat.zero_le _) f g
  rw [←hR,hPair] at chain
  simpa only [full_transform_stops C D hStop] using chain.symm

theorem terminal_weight (cut : ℕ) (f g C D : K[X]) (R : Transform K)
    (hR : R=partialTransform cut f g) (hPair : act R f g=(C,D))
    (hStop : (halfPair C D).2=0) :
    prefixWeight cut f g*prefixWeight ((C.natDegree+1)/2) C D=prefixWeight 0 f g := by
  have chain:=prefixWeight_composition 0 cut (Nat.zero_le _) f g
  rw [←hR,hPair,full_weight_stops C D hStop] at chain
  exact chain.symm

theorem continued_pair_global (cut : ℕ) (f g C D : K[X]) (R : Transform K)
    (hR : R=partialTransform cut f g) (hPair : act R f g=(C,D))
    (hDegree : C.natDegree ≤ cut) (hContinue : (halfPair C D).2≠0) :
    act (compose (continuedTransform C D) R) f g=continuedPair C D ∧
      compose (continuedTransform C D) R=
        partialTransform (halfPair C D).2.natDegree f g := by
  constructor
  · rw [act_compose,hPair]
    exact continued_act C D
  · exact NLAPolynomialFullGcdPrefixBridge.continuedTransform_global_prefix
      cut f g C D R hR hPair hDegree hContinue

theorem prefix_support (cut : ℕ) (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (P : ℕ) (hP : f.natDegree+1 ≤ P) :
    ∀ r < 4,(NLAPolynomialMatrixJoin.entry (partialTransform cut f g) r).degree < (P : WithBot ℕ) := by
  have b:=partialTransform_degree_bound cut f g hOrder
  have hp : (f.natDegree-(act (partialTransform cut f g) f g).1.natDegree : WithBot ℕ) < (P : WithBot ℕ) := by
    exact_mod_cast (show f.natDegree-(act (partialTransform cut f g) f g).1.natDegree < P by omega)
  intro r hr
  interval_cases r
  · exact b.1.trans_lt hp
  · exact b.2.1.trans_lt hp
  · exact b.2.2.1.trans_lt hp
  · exact b.2.2.2.trans_lt hp

theorem composed_prefix_support (cut : ℕ) (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (S R : Transform ℂ) (hPrefix : compose S R=partialTransform cut f g)
    (P : ℕ) (hP : f.natDegree+1 ≤ P) :
    ∀ r < 4,(NLAPolynomialMatrixJoin.entry (compose S R) r).degree < (P : WithBot ℕ) := by
  rw [hPrefix]
  exact prefix_support cut f g hOrder P hP

theorem next_raw_counts (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree)
    (hContinue : (halfPair f g).2≠0) :
    (halfPair f g).2.natDegree+1 ≤ (f.natDegree+1)/2 ∧
      (halfPair f g).1.natDegree+1 ≤ f.natDegree+1 ∧
      (continuedPair f g).1.natDegree < f.natDegree := by
  refine ⟨continued_size_half f g hContinue,?_,continued_size_lt f g hContinue⟩
  have h:=partial_first_natDegree_le ((f.natDegree+1)/2) f g hOrder
  change (halfPair f g).1.natDegree ≤ f.natDegree at h
  omega

end NLAPolynomialFullGcdOuterPrefix
end
