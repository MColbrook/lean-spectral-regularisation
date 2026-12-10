module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeEntryWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdFirstChildInputsWork

@[expose] public section

/-! The raw nonbase node reaches its first smaller child through the actual
scan, guard, high-part copies and saved-frame writes. All child input promises
are derived from NodeInputs. The intermediate ready state is ghost data for
describing the frame already written by the fixed program. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdRawFirstCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec
open NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialFirstChildEntry (parentMetadata)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

theorem raw_first_call (radix B : ℕ) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hg : g ≠ 0) (hNonconstant : 0 < f.natDegree) :
    let P := f.natDegree+1
    let m := P/2
    ∃ ticks ready child,
      execute (rootProgram radix) ticks initial = some child ∧
      NodeInputs radix B f g {ready with pc := 0} ∧
      ready.indices 1501 = g.natDegree+1 ∧
      ready.indices 1510 = f.natDegree ∧
      ready.memory = initial.memory ∧
      (∀ i, 1531 ≤ i → i ≠ 1550 → i ≠ 1551 → ready.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → ready.registers i = initial.registers i) ∧
      word ready 32 33 = 1 ∧ word ready 34 35 = f.leadingCoeff ∧
      NodeInputs radix B (highPart m f) (highPart m g) child ∧
      (highPart m f).natDegree < f.natDegree ∧
      child.indices 1590 = ready.indices 1590+39 ∧ child.indices 1600 = ready.indices 1600 ∧
      child.indices 1605 = ready.indices 1605 ∧
      child.indices 1601 = ready.indices 1601+2*((P-m)+(ready.indices 1501-m)) ∧
      (∀ i < 31, parentMetadata ready m i ≤ B) ∧
      (∀ i < 31, child.memory (ready.indices 1605+ready.indices 1590+i) = (parentMetadata ready m i : ℝ)) ∧
      (∀ i < 8, child.memory (ready.indices 1605+ready.indices 1590+31+i) = ready.registers (32+i)) ∧
      (∀ x, (x < ready.indices 1600+ready.indices 1601 ∨
          ready.indices 1600+child.indices 1601 ≤ x) →
        (x < ready.indices 1605+ready.indices 1590 ∨ ready.indices 1605+ready.indices 1590+39 ≤ x) →
        child.memory x = ready.memory x) ∧
      (∀ i, 1700 ≤ i → child.indices i = ready.indices i) ∧
      (∀ i, 8 ≤ i → child.registers i = ready.registers i) ∧
      ticks ≤ 40*(P+initial.indices 1501)+358 := by
  dsimp only
  obtain ⟨te,ready,entry,pcReady,inputReady,countReady,workReady,degreeReady,clearReady,
    weightReady,leadingReady,leadingGReady,memoryReady,indexReady,registerReady,costEntry⟩ :=
    NLAPolynomialHalfGcdNodeEntry.nonbase_entry radix B f g initial input hg hNonconstant
  obtain ⟨tc,child,call,inputChild,rankChild,cursorChild,arenaChild,stackChild,frontierChild,
    boundFrame,naturalFrame,scalarFrame,memoryChild,indexChild,registerChild,costChild⟩ :=
    NLAPolynomialHalfGcdFirstChildInputs.first_child_inputs radix B f g ready inputReady hNonconstant
      pcReady degreeReady workReady clearReady
  have whole := NLAScalarTrialSelector.execute_trans _ te tc initial ready child entry call
  refine ⟨te+tc,ready,child,whole,inputReady,countReady,degreeReady,memoryReady,indexReady,registerReady,
    weightReady,leadingReady,inputChild,rankChild,cursorChild,arenaChild,stackChild,frontierChild,
    boundFrame,naturalFrame,scalarFrame,?_,indexChild,registerChild,?_⟩
  · intro x hx hs
    rw [frontierChild] at hx
    exact memoryChild x hx hs
  · have mBound := inputReady.second_count
    have trimmed : ready.indices 1501 ≤ initial.indices 1501 := by
      rw [countReady]
      have h : g.natDegree < initial.indices 1501 := by
        have h := input.second_support
        rw [degree_eq_natDegree hg] at h
        exact_mod_cast h
      omega
    omega

end NLAPolynomialHalfGcdRawFirstCall
end
