module

public import SpectralRegularisation

@[expose] public section
set_option autoImplicit false
namespace NLAComplexOneWord
open DeterministicSpectralRegularisation

def oneProgram : Program := [.literal 0 1 1,.write 16 0 2,.halt]

def oneResult (s : MachineState) : MachineState :=
  {s with
    pc:=2
    registers:=Function.update s.registers 0 1
    memory:=Function.update s.memory (s.indices 16) 1}

theorem oneProgram_execute (s : MachineState) (hp : s.pc=0) :
    execute oneProgram 2 s=some (oneResult s) := by
  simp [execute,step,oneProgram,oneResult,hp]

theorem oneProgram_correct (s : MachineState) (hp : s.pc=0) :
    ∃final,execute oneProgram 2 s=some final ∧ Halted oneProgram final ∧
      final.memory (s.indices 16)=1 ∧
      (∀x,x≠s.indices 16 → final.memory x=s.memory x) ∧
      final.indices=s.indices ∧
      (∀i,1≤ i → final.registers i=s.registers i) := by
  refine ⟨oneResult s,oneProgram_execute s hp,?_,?_,?_,rfl,?_⟩
  · rfl
  · simp [oneResult]
  · intro x hx
    exact Function.update_of_ne hx _ _
  · intro i hi
    exact Function.update_of_ne (by omega : i≠0) _ _

end NLAComplexOneWord
