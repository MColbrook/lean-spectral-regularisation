module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilDataWork

@[expose] public section

/-! Both scalar components are saved and restored by actual charged copies.
The REAL bank is distinct from the natural-index bank at the same addresses. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

def saved (s : MachineState) : MachineState :=
  {s with
    pc:=2
    registers:=Function.update
      (Function.update s.registers 126020 (s.registers 20)) 126021 (s.registers 21)}

def scalarRestored (s : MachineState) : MachineState :=
  {s with
    pc:=2
    registers:=Function.update
      (Function.update s.registers 20 (s.registers 126020)) 21 (s.registers 126021)}

theorem save_correct (s : MachineState) (hp : s.pc=0) :
    execute saveProgram 2 s=some (saved s) ∧ Halted saveProgram (saved s) := by
  constructor
  · simp [saveProgram,saved,execute,step,hp,Function.update]
  · rfl

theorem restore_correct (s : MachineState) (hp : s.pc=0) :
    execute restoreProgram 2 s=some (scalarRestored s) ∧ Halted restoreProgram (scalarRestored s) := by
  constructor
  · simp [restoreProgram,scalarRestored,execute,step,hp,Function.update]
  · rfl

theorem saved_values (s : MachineState) :
    (saved s).registers 126020=s.registers 20 ∧ (saved s).registers 126021=s.registers 21 := by
  simp [saved,Function.update]

theorem saved_frame (s : MachineState) (i : ℕ) (h20 : i≠126020) (h21 : i≠126021) :
    (saved s).registers i=s.registers i := by
  simp [saved,Function.update,h20,h21]

theorem scalarRestored_values (s : MachineState) :
    (scalarRestored s).registers 20=s.registers 126020 ∧
      (scalarRestored s).registers 21=s.registers 126021 := by
  simp [scalarRestored,Function.update]

theorem scalarRestored_frame (s : MachineState) (i : ℕ) (h20 : i≠20) (h21 : i≠21) :
    (scalarRestored s).registers i=s.registers i := by
  simp [scalarRestored,Function.update,h20,h21]

end NLARootFirstIndividualPencil
end
