module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeProgramWork

@[expose] public section

/-! Finite instruction-syntax certificates for protected metadata and reals.
These are kernel reductions of code destinations, not native execution. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeFrames
open DeterministicSpectralRegularisation NLASeedDescendingVandermondeProgram

def IndexFrame (s t : MachineState) : Prop :=
  ∀ i,(5 ≤ i ∧ i < 98100 ∧ i≠1120) ∨ 98192 < i → t.indices i=s.indices i

theorem index_write_regions : vandermondeProgram.all (fun inst =>
    match inst.indexDestination with
    | none => true
    | some d => decide (d < 5 ∨ d=1120 ∨ (98100 ≤ d ∧ d ≤ 98192)))=true := by
  decide

theorem keeps_protected_index (i : ℕ)
    (hi : (5 ≤ i ∧ i < 98100 ∧ i≠1120) ∨ 98192 < i) :
    programKeepsIndex vandermondeProgram i := by
  apply List.all_eq_true.mpr
  intro inst hmem
  have hg:=(List.all_eq_true.mp index_write_regions) inst hmem
  apply decide_eq_true
  cases hd : inst.indexDestination with
  | none => simp [hd]
  | some d =>
    have hr : d < 5 ∨ d=1120 ∨ (98100 ≤ d ∧ d ≤ 98192) := by
      simpa only [hd,decide_eq_true_eq] using hg
    simp only [hd,ne_eq,Option.some.injEq]
    omega

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow vandermondeProgram 12 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execution_frames (ticks : ℕ) (initial final : MachineState)
    (he : execute vandermondeProgram ticks initial=some final) :
    IndexFrame initial final ∧ (∀ i,12 ≤ i → final.registers i=initial.registers i) := by
  constructor
  · intro i hi
    exact execute_keeps_index vandermondeProgram i ticks initial final (keeps_protected_index i hi) he
  · exact NLARealRegisterFrames.execute_keeps_large_reals vandermondeProgram 12 ticks initial final real_writes he

end NLASeedDescendingVandermondeFrames
end
