module

public import SpectralRegularisation.Implementation.RootSeedKrylovProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def captureAssignments : List Assignment := [
  .literal 60009 0,.literal 60007 1,.literal 60008 2,
  .add 60000 0 60009,.add 60001 15 60009,.add 60002 16 60009,
  .add 60003 17 60009,.add 60004 18 60009,.add 60005 19 60009,.literal 60006 0]

def rowAssignments : List Assignment := [
  .mul 60010 60000 60006,.mul 60010 60008 60010,.add 60010 60003 60010,
  .add 0 60000 60009,.add 15 60004 60009,.add 16 60010 60009]

def productAssignments : List Assignment := [
  .add 47000 60000 60009,.add 47001 60007 60009,.add 47002 60001 60009,
  .add 47003 60004 60009,.add 47004 60005 60009]

def downAssignments : List Assignment := [.add 0 60000 60009,.add 15 60005 60009,.add 16 60004 60009]

def advanceAssignments : List Assignment := [.add 60006 60006 60007]

def transposeAssignments : List Assignment := [
  .add 3200 60000 60009,.add 3201 60000 60009,.add 3202 60003 60009,.add 3203 60002 60009]

def restoreAssignments : List Assignment := [
  .add 0 60000 60009,.add 15 60001 60009,.add 16 60002 60009,
  .add 17 60003 60009,.add 18 60004 60009,.add 19 60005 60009]

theorem capture_program_eq : captureProgram=program captureAssignments:=rfl
theorem row_program_eq : rowSetupProgram=program rowAssignments:=rfl
theorem product_program_eq : productSetupProgram=program productAssignments:=rfl
theorem down_program_eq : downSetupProgram=program downAssignments:=rfl
theorem advance_program_eq : advanceProgram=program advanceAssignments:=rfl
theorem transpose_program_eq : transposeSetupProgram=program transposeAssignments:=rfl
theorem restore_program_eq : restoreProgram=program restoreAssignments:=rfl

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 10 s=some (run captureAssignments s) ∧
    Halted captureProgram (run captureAssignments s) ∧ (run captureAssignments s).pc=10 := by
  simpa only [capture_program_eq,show captureAssignments.length=10 by rfl] using program_correct captureAssignments s hpc

theorem row_execute (s : MachineState) (hpc : s.pc=0) :
    execute rowSetupProgram 6 s=some (run rowAssignments s) ∧
    Halted rowSetupProgram (run rowAssignments s) ∧ (run rowAssignments s).pc=6 := by
  simpa only [row_program_eq,show rowAssignments.length=6 by rfl] using program_correct rowAssignments s hpc

theorem product_execute (s : MachineState) (hpc : s.pc=0) :
    execute productSetupProgram 5 s=some (run productAssignments s) ∧
    Halted productSetupProgram (run productAssignments s) ∧ (run productAssignments s).pc=5 := by
  simpa only [product_program_eq,show productAssignments.length=5 by rfl] using program_correct productAssignments s hpc

theorem down_execute (s : MachineState) (hpc : s.pc=0) :
    execute downSetupProgram 3 s=some (run downAssignments s) ∧
    Halted downSetupProgram (run downAssignments s) ∧ (run downAssignments s).pc=3 := by
  simpa only [down_program_eq,show downAssignments.length=3 by rfl] using program_correct downAssignments s hpc

theorem advance_execute (s : MachineState) (hpc : s.pc=0) :
    execute advanceProgram 1 s=some (run advanceAssignments s) ∧
    Halted advanceProgram (run advanceAssignments s) ∧ (run advanceAssignments s).pc=1 := by
  simpa only [advance_program_eq,show advanceAssignments.length=1 by rfl] using program_correct advanceAssignments s hpc

theorem transpose_execute (s : MachineState) (hpc : s.pc=0) :
    execute transposeSetupProgram 4 s=some (run transposeAssignments s) ∧
    Halted transposeSetupProgram (run transposeAssignments s) ∧ (run transposeAssignments s).pc=4 := by
  simpa only [transpose_program_eq,show transposeAssignments.length=4 by rfl] using program_correct transposeAssignments s hpc

theorem restore_execute (s : MachineState) (hpc : s.pc=0) :
    execute restoreProgram 6 s=some (run restoreAssignments s) ∧
    Halted restoreProgram (run restoreAssignments s) ∧ (run restoreAssignments s).pc=6 := by
  simpa only [restore_program_eq,show restoreAssignments.length=6 by rfl] using program_correct restoreAssignments s hpc

end NLARootSeedKrylovMachine
end
