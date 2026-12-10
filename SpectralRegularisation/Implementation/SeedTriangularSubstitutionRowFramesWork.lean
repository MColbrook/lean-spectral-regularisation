module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowSetupWork

@[expose] public section

/-! Finite syntax certificates for all persistent row parameters and
the loop caller's metadata. These are kernel reductions of write targets. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowFrames
open DeterministicSpectralRegularisation NLASeedTriangularSubstitutionRowProgram
  NLASeedTriangularSubstitutionRowSetup

theorem index_write_regions : rowProgram.all (fun inst=>
    match inst.indexDestination with
    | none=>true
    | some d=>decide (d < 101000 ∨ d=101005 ∨ (101110 ≤ d ∧ d < 101193)))=true := by decide

theorem keeps_stable_index (i : ℕ) (hi : StableIndex i) : programKeepsIndex rowProgram i := by
  apply List.all_eq_true.mpr
  intro inst hm
  have hg:=(List.all_eq_true.mp index_write_regions) inst hm
  apply decide_eq_true
  cases hd : inst.indexDestination with
  | none=>simp [hd]
  | some d=>
    have hr : d < 101000 ∨ d=101005 ∨ (101110 ≤ d ∧ d < 101193) := by
      simpa only [hd,decide_eq_true_eq] using hg
    simp only [hd,ne_eq,Option.some.injEq]
    rcases hi with ⟨hi,he,hreg⟩
    omega

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow rowProgram 26 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execution_frames (ticks : ℕ) (initial final : MachineState)
    (he : execute rowProgram ticks initial=some final) :
    (∀ i,StableIndex i → final.indices i=initial.indices i) ∧
      (∀ i,26 ≤ i → final.registers i=initial.registers i) := by
  constructor
  · intro i hi
    exact execute_keeps_index rowProgram i ticks initial final (keeps_stable_index i hi) he
  · exact NLARealRegisterFrames.execute_keeps_large_reals rowProgram 26 ticks initial final real_writes he

end NLASeedTriangularSubstitutionRowFrames
end
