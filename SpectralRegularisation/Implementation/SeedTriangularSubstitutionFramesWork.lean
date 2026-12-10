module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionProgramWork

@[expose] public section

/-! Kernel-reduced finite write certificates for the whole fixed139 program. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionFrames
open DeterministicSpectralRegularisation NLASeedTriangularSubstitutionProgram

theorem index_write_regions : substitutionProgram.all (fun inst=>
    match inst.indexDestination with
    | none=>true
    | some d=>decide (d < 19 ∨ (101005 ≤ d ∧ d < 101193)))=true := by decide

theorem keeps_index (i : ℕ) (hi : 19 ≤ i) (hj : i < 101005 ∨ 101193 ≤ i) :
    programKeepsIndex substitutionProgram i := by
  apply List.all_eq_true.mpr
  intro inst hm
  have hg:=(List.all_eq_true.mp index_write_regions) inst hm
  apply decide_eq_true
  cases hd : inst.indexDestination with
  | none=>simp [hd]
  | some d=>
    have hr : d < 19 ∨ (101005 ≤ d ∧ d < 101193) := by
      simpa only [hd,decide_eq_true_eq] using hg
    simp only [hd,ne_eq,Option.some.injEq]
    omega

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow substitutionProgram 26 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execution_frames (ticks : ℕ) (initial final : MachineState)
    (he : execute substitutionProgram ticks initial=some final) :
    (∀ i,19 ≤ i → i < 101005 ∨ 101193 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,26 ≤ i → final.registers i=initial.registers i) := by
  constructor
  · intro i hi hj
    exact execute_keeps_index substitutionProgram i ticks initial final (keeps_index i hi hj) he
  · exact NLARealRegisterFrames.execute_keeps_large_reals substitutionProgram 26 ticks initial final real_writes he

end NLASeedTriangularSubstitutionFrames
end
