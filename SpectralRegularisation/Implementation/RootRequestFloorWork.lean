module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! The manuscript's per-call lower precision bound is actual finite control.
This uses only natural literals, addition and comparison; max is a ghost
postcondition, not an instruction. Ordinary m0/request4500 are the inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRequestFloor
open DeterministicSpectralRegularisation

def floorProgram : Program := [
  .indexLiteral 33310 0 1,.indexLiteral 33312 1 2,.indexAdd 33313 0 33312 3,
  .indexBranchLT 4500 33313 4 5,.indexAdd 4500 33313 33310 5,.halt]

def ready (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update (Function.update s.indices 33310 0) 33312 1) 33313 (s.indices 0+1)}

def raised (s : MachineState) : MachineState :=
  {ready s with pc:=5,indices:=Function.update (ready s).indices 4500 (s.indices 0+1)}

theorem floor_length : floorProgram.length=6 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute floorProgram 3 s=some (ready s) := by
  simp [execute,step,floorProgram,ready,hpc]

theorem floor_halted (s : MachineState) (hpc : s.pc=5) : Halted floorProgram s := by
  simp [Halted,floorProgram,hpc]

theorem floorProgram_correct (m b : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 0=m) (hB : s.indices 4500=b) :
    ∃ ticks final,execute floorProgram ticks s=some final ∧ Halted floorProgram final ∧
      final.pc=5 ∧ ticks ≤ 5 ∧ final.indices 4500=max b (m+1) ∧
      final.indices 33313=m+1 ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i∉[4500,33310,33312,33313] → final.indices i=s.indices i) := by
  have hSetup:=setup_execute s hpc
  by_cases hLow : b < m+1
  · have hTail : execute floorProgram 2 (ready s)=some (raised s) := by
      simp [execute,step,floorProgram,ready,raised,hM,hB,hLow]
    have hAll : execute floorProgram 5 s=some (raised s) := by
      rw [show 5=3+2 from rfl,execute_add,hSetup,Option.bind_some]
      exact hTail
    refine ⟨5,raised s,hAll,floor_halted _ rfl,rfl,le_rfl,?_,?_,rfl,rfl,?_⟩
    · simp [raised,hM,max_eq_right (by omega : b ≤ m+1)]
    · simp [raised,ready,hM]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      simp [raised,ready,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1,
        Function.update_of_ne hi.2.2.1,Function.update_of_ne hi.2.2.2]
  · have hTail : execute floorProgram 1 (ready s)=some {ready s with pc:=5} := by
      simp [execute,step,floorProgram,ready,hM,hB,hLow]
    have hAll : execute floorProgram 4 s=some {ready s with pc:=5} := by
      rw [show 4=3+1 from rfl,execute_add,hSetup,Option.bind_some]
      exact hTail
    refine ⟨4,{ready s with pc:=5},hAll,floor_halted _ rfl,rfl,by decide,?_,?_,rfl,rfl,?_⟩
    · simp [ready,hB,max_eq_left (by omega : m+1 ≤ b)]
    · simp [ready,hM]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      simp [ready,Function.update_of_ne hi.2.1,Function.update_of_ne hi.2.2.1,Function.update_of_ne hi.2.2.2]

end NLARootRequestFloor
end
