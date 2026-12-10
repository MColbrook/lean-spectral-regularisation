module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation

def difference : Program :=
  [.read 3 91 1,.indexAdd 91 91 92 2,.read 4 91 3,.indexAdd 91 91 92 4,
   .sub 3 8 3 5,.sub 4 9 4 6,.indexAdd 93 93 92 7,.halt]

def differences (s : MachineState) : MachineState where
  pc:=7
  registers:=Function.update (Function.update s.registers 3 (s.registers 8-s.memory (s.indices 91))) 4
    (s.registers 9-s.memory (s.indices 91+1))
  indices:=Function.update (Function.update s.indices 91 (s.indices 91+2)) 93 (s.indices 93+1)
  memory:=s.memory

theorem differences_run (s : MachineState) (one : s.indices 92=1) :
    execute difference 7 {s with pc:=0}=some (differences s) ∧ Halted difference (differences s) := by
  constructor
  · simp [execute,step,difference,differences,one]
    funext j;simp [Function.update_apply];split_ifs <;> simp_all
  · rfl

end NLARootAssemblyGridRadius
end
