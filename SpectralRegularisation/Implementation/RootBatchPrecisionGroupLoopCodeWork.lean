module

public import SpectralRegularisation.Implementation.RootBatchProcessPrecisionRunWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation

/-- Guard on the unprocessed row cursor, then increment the independent
group counter after the body has scanned one whole run. -/
def precisionGroupLoop (body : Program) : Program :=
  embedProgram [.indexBranchLT 180000 180001 1 (body.length+1)] body [.halt]
    (.indexAdd 180012 180012 180003 0)

def afterGroup (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update s.indices 180012 (s.indices 180012+s.indices 180003)}

theorem group_loop_enter (body : Program) (s : MachineState) (pc : s.pc = 0)
    (inside : s.indices 180000 < s.indices 180001) :
    execute (precisionGroupLoop body) 1 s = some {s with pc := 1} := by
  simp [execute,step,precisionGroupLoop,embedProgram,pc,inside]

theorem group_loop_exit (body : Program) (s : MachineState) (pc : s.pc = 0)
    (outside : s.indices 180001 ≤ s.indices 180000) :
    execute (precisionGroupLoop body) 1 s = some {s with pc := body.length+1} ∧
      Halted (precisionGroupLoop body) {s with pc := body.length+1} := by
  simp [execute,step,precisionGroupLoop,embedProgram,pc,not_lt.mpr outside,Halted,
    List.getElem?_append,Nat.add_comm]

theorem group_loop_body (body : Program) (s f : MachineState) (t : ℕ)
    (pc : s.pc = 0) (run : execute body t s = some f) (halt : Halted body f) :
    execute (precisionGroupLoop body) t {s with pc := 1} = some (relocateState 1 f) ∧
      (precisionGroupLoop body)[(relocateState 1 f).pc]? = some (.indexAdd 180012 180012 180003 0) := by
  have trace := embedProgram_execute [.indexBranchLT 180000 180001 1 (body.length+1)] body [.halt]
    (.indexAdd 180012 180012 180003 0) t s f run
  have stop := embedProgram_halt_target [.indexBranchLT 180000 180001 1 (body.length+1)] body [.halt]
    (.indexAdd 180012 180012 180003 0) f halt
  simpa only [precisionGroupLoop,List.length_singleton,relocateState,pc,Nat.add_zero] using And.intro trace stop

theorem group_loop_return (body : Program) (s : MachineState)
    (instruction : (precisionGroupLoop body)[s.pc]? = some (.indexAdd 180012 180012 180003 0)) :
    execute (precisionGroupLoop body) 1 s = some (afterGroup s) := by
  simp [execute,step,instruction,afterGroup]

theorem after_group_index_frame (s : MachineState) (k : ℕ) (other : k ≠ 180012) :
    (afterGroup s).indices k = s.indices k := by simp [afterGroup,Function.update_of_ne other]

end NLARootBatch.PrecisionGroups
end
