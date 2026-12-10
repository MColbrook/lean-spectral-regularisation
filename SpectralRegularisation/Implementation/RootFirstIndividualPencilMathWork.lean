module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilDataWork

@[expose] public section

/-! Exact counts and halt target for the fixed seven-stage actual pencil. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem assignment_lengths : initialAssignments.length=38 ∧ pairAssignments.length=9 ∧
    finishAssignments.length=29 ∧ sources.length=7 ∧ saveProgram.length=3 ∧ restoreProgram.length=3 := by decide

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

end NLARootFirstIndividualPencil
end
