module

public import SpectralRegularisation.Implementation.PositiveInverseSubtreeSpecWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseSubtreeFrames
open DeterministicSpectralRegularisation NLAPositiveInverseLayout NLAPositiveInverseSubtreeSpec
open NLAMatrixMemoryRefinement

theorem child_base_le_arena_end (q R base n : ℕ) : childBase q R base n ≤ arenaEnd q R base n := by
  dsimp only [childBase,arenaEnd]
  calc
    base+arenaCoefficient q R*n*n ≤ base+arenaCoefficient q R*n*n+arenaCoefficient q R*n*n := Nat.le_add_right _ _
    _ = base+2*arenaCoefficient q R*n*n := by ring

theorem _root_.NLAPositiveInverseSubtreeSpec.Outcome.before {q R : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {level n base stack depth : ℕ} {initial final : MachineState} {ticks : ℕ}
    (h : Outcome scheme level n base stack depth initial final ticks)
    (stop : ℕ) (hOutput : stop ≤ output base n) (hStack : stop ≤ stack) :
    ∀ a, a < stop → final.memory a = initial.memory a := by
  intro a ha
  exact h.memory a (Or.inl (ha.trans_le hOutput)) (Or.inl (ha.trans_le hStack))

theorem _root_.NLAPositiveInverseSubtreeSpec.Outcome.parent_slot {q R : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {level d parentN parentBase parentStack depth : ℕ} {initial final : MachineState} {ticks : ℕ}
    (h : Outcome scheme level d (childBase q R parentBase parentN) (parentStack+3) depth initial final ticks)
    (hD : d ≤ parentN) (hSpace : arenaEnd q R parentBase parentN ≤ parentStack)
    (offset : ℕ) (hOffset : offset ≤ 26) :
    readMatrix final.memory (slot parentBase parentN offset) d =
      readMatrix initial.memory (slot parentBase parentN offset) d := by
  have hEnd : slot parentBase parentN offset+2*d*d ≤ childBase q R parentBase parentN :=
    (source_slot_before_product parentBase parentN d offset hD hOffset).trans
      ((Nat.le_add_right _ _).trans (product_output_before_child q R parentBase parentN d hD))
  have hChildBefore := child_base_le_arena_end q R parentBase parentN
  apply NLAMatrixPaddingMemory.readMatrix_low_frame initial.memory final.memory (slot parentBase parentN offset) d
    (childBase q R parentBase parentN) hEnd
  exact h.before _ (by dsimp only [output,slot];omega) (by omega)

theorem _root_.NLAPositiveInverseSubtreeSpec.Outcome.saved_parent {q R : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {level d child parentStack depth : ℕ} {initial final : MachineState} {ticks : ℕ}
    (h : Outcome scheme level d child (parentStack+3) depth initial final ticks)
    (hSpace : arenaEnd q R child d ≤ parentStack) :
    ∀ i < 3, final.memory (parentStack+i) = initial.memory (parentStack+i) := by
  intro i hi
  exact h.memory _ (Or.inr (by omega)) (Or.inl (by omega))

theorem _root_.NLAPositiveInverseSubtreeSpec.Outcome.parent_frame {q R : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    {level d child parentN parentBase parentStack depth : ℕ} {initial final : MachineState} {ticks : ℕ}
    (h : Outcome scheme level d child (parentStack+3) depth initial final ticks)
    (hOutput : output parentBase parentN ≤ output child d)
    (hEnd : arenaEnd q R child d ≤ arenaEnd q R parentBase parentN) :
    ∀ a, (a < output parentBase parentN ∨ arenaEnd q R parentBase parentN ≤ a) →
      (a < parentStack ∨ parentStack+3*(level+1) ≤ a) → final.memory a = initial.memory a := by
  intro a ha hs
  exact h.memory a (by omega) (by omega)

end NLAPositiveInverseSubtreeFrames
