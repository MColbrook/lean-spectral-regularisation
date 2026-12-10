module

public import SpectralRegularisation.Implementation.PhaseNodeCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagWrite
open DeterministicSpectralRegularisation

/-- One ordinary real flag per trial. The tested node flag is an index word. -/
def markProgram : Program := [
  .indexLiteral 37025 0 1,.indexBranchLT 37025 37001 2 5,
  .indexAdd 37024 37021 1 3,.literal 0 1 4,.write 37024 0 5,.halt]

def markedMemory (memory : ℕ → ℝ) (base q flag : ℕ) : ℕ → ℝ :=
  if flag=0 then memory else Function.update memory (base+q) 1

def markState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 37025 0
  if s.indices 37001=0 then {s with pc:=5,indices:=i}
  else {s with pc:=5,indices:=Function.update i 37024 (s.indices 37021+s.indices 1),registers:=Function.update s.registers 0 1,memory:=Function.update s.memory (s.indices 37021+s.indices 1) 1}

theorem markProgram_length : markProgram.length=6 := by decide

theorem mark_execute (s : MachineState) (hpc : s.pc=0) :
    execute markProgram (if s.indices 37001=0 then 2 else 5) s=some (markState s) := by
  by_cases h : s.indices 37001=0
  · simp [execute,step,markProgram,hpc,h,markState]
  · have hp : 0<s.indices 37001 := Nat.pos_of_ne_zero h
    simp [execute,step,markProgram,hpc,h,hp,markState]

theorem markProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ ticks final, execute markProgram ticks s=some final ∧ Halted markProgram final ∧
      final.pc=5 ∧ ticks≤5 ∧
      final.memory=markedMemory s.memory (s.indices 37021) (s.indices 1) (s.indices 37001) ∧
      (∀ i : ℕ, i≠37024 → i≠37025 → final.indices i=s.indices i) ∧
      (∀ r : ℕ, 1≤r → final.registers r=s.registers r) := by
  refine ⟨if s.indices 37001=0 then 2 else 5,markState s,mark_execute s hpc,?_,?_,?_,?_,?_,?_⟩
  all_goals by_cases h : s.indices 37001=0
  all_goals simp_all [Halted,markProgram,markState,markedMemory,Function.update_of_ne]
  all_goals
    intro r hr
    simp [Function.update_of_ne (by omega : r≠0)]

end NLAPhaseFlagWrite
