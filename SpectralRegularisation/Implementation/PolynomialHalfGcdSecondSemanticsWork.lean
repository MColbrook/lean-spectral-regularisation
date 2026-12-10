module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdChildSemanticsWork

@[expose] public section

/-! Exact semantic interface for the continuing parent's second return.
These are implications from canonical child data, not execution theorems;
the global recursion must derive that child's real trace. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdSecondSemantics
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdPrefix NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift NLAPolynomialResultantPrefix
open NLAPolynomialHalfGcdNodeSpec
open NLAResultantScalarFactorMachine (word)

theorem continue_reference (small big : ℕ) (hBig : small ≤ big) (f g : Polynomial ℂ)
    (hContinue : ¬((act (partialTransform big f g) f g).2 = 0 ∨
      (act (partialTransform big f g) f g).2.natDegree < small)) :
    let R := partialTransform big f g
    let C := (act R f g).1
    let D := (act R f g).2
    let S := partialTransform small D (C%D)
    compose S (compose (step (C/D)) R) = partialTransform small f g ∧
      act (compose S (compose (step (C/D)) R)) f g = act S D (C%D) ∧
      (prefixWeight big f g*((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree))*
        prefixWeight small D (C%D) = prefixWeight small f g := by
  dsimp only
  let R := partialTransform big f g
  let C := (act R f g).1
  let D := (act R f g).2
  have hp := partialTransform_prefix small big hBig f g
  have hw := prefixWeight_composition small big hBig f g
  have hm : partialTransform small C D = compose (partialTransform small D (C%D)) (step (C/D)) := by
    rw [partialTransform]
    exact dite_eq_right hContinue
  have hweight : prefixWeight small C D =
      ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)*prefixWeight small D (C%D) := by
    rw [prefixWeight]
    exact dite_eq_right hContinue
  refine ⟨?_,?_,?_⟩
  · change compose (partialTransform small D (C%D)) (compose (step (C/D)) R) = _
    rw [hp]
    change _ = compose (partialTransform small C D) R
    rw [hm,compose_assoc]
  · rw [act_compose,act_compose,act_division_step]
  · rw [hw]
    change _ = prefixWeight big f g*prefixWeight small C D
    rw [hweight,mul_assoc]

theorem completed_second_fields (radix small big : ℕ) (f g : Polynomial ℂ)
    (hBig : small ≤ big) (hTwice : big ≤ 2*small) (hLevel : big ≤ f.natDegree)
    (hContinue : ¬((act (partialTransform big f g) f g).2 = 0 ∨
      (act (partialTransform big f g) f g).2.natDegree < small))
    (childInitial current : MachineState) :
    let R := partialTransform big f g
    let C := (act R f g).1
    let D := (act R f g).2
    let shift := 2*small-D.natDegree
    let S := partialTransform ((D.natDegree-shift+1)/2) (highPart shift D) (highPart shift (C%D))
    Completed radix (highPart shift D) (highPart shift (C%D)) childInitial current →
    S = partialTransform small D (C%D) ∧
      compose S (compose (step (C/D)) R) = partialTransform small f g ∧
      shift+current.indices 1620 = (act (partialTransform small f g) f g).1.natDegree ∧
      word current 50 51 = (act (partialTransform small f g) f g).1.leadingCoeff ∧
      (act (partialTransform small f g) f g).1 ≠ 0 ∧
      (prefixWeight big f g*((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree))*
        (((-1:ℂ)^(shift*((D.natDegree-shift)+current.indices 1620))*
          word current 52 53^(shift*shift)*(word current 50 51/D.leadingCoeff)^shift)*word current 48 49) =
        prefixWeight small f g ∧ current.indices 1609 ≤ f.natDegree+1 := by
  dsimp only
  let R := partialTransform big f g
  let C := (act R f g).1
  let D := (act R f g).2
  let shift := 2*small-D.natDegree
  let cut := (D.natDegree-shift+1)/2
  let S := partialTransform cut (highPart shift D) (highPart shift (C%D))
  intro child
  change ¬(D = 0 ∨ D.natDegree < small) at hContinue
  have hD : D ≠ 0 := by intro hz;exact hContinue (Or.inl hz)
  have lower : small ≤ D.natDegree := by by_contra h;exact hContinue (Or.inr (by omega))
  have upper : D.natDegree < big := (partialTransform_stops big f g).resolve_left hD
  have hShift : shift ≤ D.natDegree := by dsimp [shift];omega
  have cutEq : shift+cut = small := by dsimp [shift,cut];omega
  obtain ⟨matrixEq,degreeFull,leadingFull,nonzeroFull,weightFull,countBound,countParent⟩ :=
    NLAPolynomialHalfGcdChildSemantics.completed_high_child_fields radix shift D (C%D) hD hShift
      (remainder_natDegree_le_divisor C D hD) childInitial current child
  have actualCutEq : shift+(D.natDegree-shift+1)/2 = small := cutEq
  have sEq : S = partialTransform small D (C%D) := by
    change S = partialTransform (shift+cut) D (C%D) at matrixEq
    rw [cutEq] at matrixEq
    exact matrixEq
  obtain ⟨joinEq,actEq,weightEq⟩ := continue_reference small big hBig f g hContinue
  change compose (partialTransform small D (C%D)) (compose (step (C/D)) R) = partialTransform small f g at joinEq
  change act (compose (partialTransform small D (C%D)) (compose (step (C/D)) R)) f g =
    act (partialTransform small D (C%D)) D (C%D) at actEq
  change (prefixWeight big f g*((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree))*
    prefixWeight small D (C%D) = prefixWeight small f g at weightEq
  have fullAct : act (partialTransform small f g) f g = act S D (C%D) := by
    rw [←joinEq]
    simpa only [sEq] using actEq
  refine ⟨sEq,?_,?_,?_,?_,?_,?_⟩
  · change compose S (compose (step (C/D)) R) = partialTransform small f g
    rw [sEq]
    exact joinEq
  · rw [fullAct]
    exact degreeFull
  · rw [fullAct]
    exact leadingFull
  · rw [fullAct]
    exact nonzeroFull
  · rw [weightFull]
    rw [actualCutEq]
    exact weightEq
  · have count := child.count_le_rank
    rw [highPart_natDegree] at count
    omega

theorem composed_parity_determinant (S E : Transform ℂ) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1)
    (hS : determinant S = C ((-1:ℂ)^p)) (hE : determinant E = C ((-1:ℂ)^q)) :
    determinant (compose S E) = C ((-1:ℂ)^((p+q)%2)) := by
  rw [determinant_compose,hS,hE,←map_mul]
  congr 1
  interval_cases p <;> interval_cases q <;> norm_num

end NLAPolynomialHalfGcdSecondSemantics
end
