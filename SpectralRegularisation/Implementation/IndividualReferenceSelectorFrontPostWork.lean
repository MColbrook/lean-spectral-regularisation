module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Actual per-point maximum/count update, reading the score word that the
preceding point call physically wrote. Strict comparisons preserve all ties. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontPost
open DeterministicSpectralRegularisation

def postProgram : Program := [
  .indexMul 114165 114106 114162 1,.indexAdd 114164 114105 114165 2,
  .read 12 114164 3,.mul 18 16 12 4,
  .branchLT 14 18 5 6,.copy 14 18 6,
  .branchLT 15 12 7 8,.indexAdd 114013 114013 114161 8,
  .indexAdd 114106 114106 114161 9,.halt]

def scoreValue (s : MachineState) : ℝ := s.memory (s.indices 114105+2*s.indices 114106)
def ratioValue (s : MachineState) : ℝ := s.registers 16*scoreValue s
def badIncrement (s : MachineState) : ℕ := if s.registers 15<scoreValue s then 1 else 0

def loaded (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update s.indices 114165 (2*s.indices 114106))
      114164 (s.indices 114105+2*s.indices 114106)
    registers:=Function.update (Function.update s.registers 12 (scoreValue s)) 18 (ratioValue s)}

def maxed (s : MachineState) : MachineState :=
  {loaded s with
    pc:=6
    registers:=Function.update (loaded s).registers 14 (max (s.registers 14) (ratioValue s))}

def counted (s : MachineState) : MachineState :=
  {maxed s with
    pc:=8
    indices:=Function.update (maxed s).indices 114013 (s.indices 114013+badIncrement s)}

def finished (s : MachineState) : MachineState :=
  {counted s with
    pc:=9
    indices:=Function.update (counted s).indices 114106 (s.indices 114106+1)}

theorem program_length : postProgram.length=10 := by decide

theorem load_execute (s : MachineState) (hp : s.pc=0) (hTwo : s.indices 114162=2) :
    execute postProgram 4 s=some (loaded s) := by
  simp [execute,step,postProgram,hp,hTwo,loaded,scoreValue,ratioValue,Nat.mul_comm]

theorem max_execute (s : MachineState) :
    ∃ ticks,ticks ≤ 2 ∧ execute postProgram ticks (loaded s)=some (maxed s) := by
  by_cases h : s.registers 14<ratioValue s
  · refine ⟨2,by omega,?_⟩
    simp [execute,step,postProgram,loaded,maxed,h,max_eq_right h.le]
  · refine ⟨1,by omega,?_⟩
    simp [execute,step,postProgram,loaded,maxed,h,max_eq_left (le_of_not_gt h)]

theorem count_execute (s : MachineState) (hOne : s.indices 114161=1) :
    ∃ ticks,ticks ≤ 2 ∧ execute postProgram ticks (maxed s)=some (counted s) := by
  by_cases h : s.registers 15<scoreValue s
  · refine ⟨2,by omega,?_⟩
    simp [execute,step,postProgram,loaded,maxed,counted,badIncrement,h,hOne]
  · refine ⟨1,by omega,?_⟩
    simp [execute,step,postProgram,loaded,maxed,counted,badIncrement,h]

theorem advance_execute (s : MachineState) (hOne : s.indices 114161=1) :
    execute postProgram 1 (counted s)=some (finished s) := by
  simp [execute,step,postProgram,counted,maxed,loaded,finished,hOne]

theorem program_correct (s : MachineState) (hp : s.pc=0)
    (hOne : s.indices 114161=1) (hTwo : s.indices 114162=2) :
    ∃ ticks,ticks ≤ 9 ∧ execute postProgram ticks s=some (finished s) ∧ Halted postProgram (finished s) := by
  obtain ⟨a,ha,heA⟩:=max_execute s
  obtain ⟨b,hb,heB⟩:=count_execute s hOne
  refine ⟨4+(a+(b+1)),by omega,?_,?_⟩
  · rw [execute_add,load_execute s hp hTwo,Option.bind_some,execute_add,heA,Option.bind_some,
      execute_add,heB,Option.bind_some]
    exact advance_execute s hOne
  · simp [Halted,postProgram,finished]

theorem finished_values (s : MachineState) :
    (finished s).indices 114106=s.indices 114106+1 ∧
    (finished s).indices 114013=s.indices 114013+badIncrement s ∧
    (finished s).registers 14=max (s.registers 14) (ratioValue s) := by
  simp [finished,counted,maxed]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory := rfl

theorem finished_indices (s : MachineState) (i : ℕ)
    (h0 : i≠114165) (h1 : i≠114164) (h2 : i≠114013) (h3 : i≠114106) :
    (finished s).indices i=s.indices i := by
  simp [finished,counted,maxed,loaded,h0,h1,h2,h3]

theorem finished_registers (s : MachineState) (i : ℕ)
    (h0 : i≠12) (h1 : i≠18) (h2 : i≠14) : (finished s).registers i=s.registers i := by
  simp [finished,counted,maxed,loaded,h0,h1,h2]

end NLAIndividualReferenceSelectorFrontPost
end
