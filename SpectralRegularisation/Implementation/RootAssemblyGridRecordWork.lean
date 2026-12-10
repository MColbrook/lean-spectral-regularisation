module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridTest
open DeterministicSpectralRegularisation

def recordProgram : Program :=
  [.read 1 15 1,.indexAdd 15 15 14 2,.read 2 15 3,.indexAdd 15 15 14 4,
   .read 3 15 5,.indexAdd 15 15 14 6,.read 4 15 7,.indexAdd 15 15 14 8,
   .read 5 15 9,.indexAdd 15 15 14 10,.indexAdd 10 10 14 11,.halt]

def loaded (s : MachineState) : MachineState where
  pc:=11
  registers:=Function.update (Function.update (Function.update (Function.update (Function.update
    s.registers 1 (s.memory (s.indices 15))) 2 (s.memory (s.indices 15+1))) 3 (s.memory (s.indices 15+2)))
      4 (s.memory (s.indices 15+3))) 5 (s.memory (s.indices 15+4))
  indices:=Function.update (Function.update s.indices 15 (s.indices 15+5)) 10 (s.indices 10+1)
  memory:=s.memory

theorem read_record (s : MachineState) (one : s.indices 14=1) :
    execute recordProgram 11 {s with pc:=0}=some (loaded s) ∧ Halted recordProgram (loaded s) := by
  constructor
  · simp [execute,step,recordProgram,loaded,one,Function.update_apply]
  · rfl

theorem read_registers (s : MachineState) :
    let r:=(loaded s).registers
    (∀ i,i≠1 → i≠2 → i≠3 → i≠4 → i≠5 → r i=s.registers i) ∧
    r 1=s.memory (s.indices 15) ∧ r 2=s.memory (s.indices 15+1) ∧ r 3=s.memory (s.indices 15+2) ∧
    r 4=s.memory (s.indices 15+3) ∧ r 5=s.memory (s.indices 15+4) := by
  dsimp only [loaded]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i a b c d e;simp [a,b,c,d,e]
  all_goals simp

end NLARootAssemblyGridTest
end
