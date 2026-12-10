module

public import SpectralRegularisation.Implementation.RootBatchProcessPrecisionRunWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.GroupDriver
open DeterministicSpectralRegularisation

/-- Scan an arbitrary body over exactly the occupied group records. The real and thin passes share this guard and increment. Reuses the embedding proof of RootBatchPrecisionGroupLoopCodeWork. -/
def groupScan (body : Program) : Program :=
  embedProgram [.indexBranchLT 181220 180012 1 (body.length+1)] body [.halt]
    (.indexAdd 181220 181220 183048 0)

def afterGroup (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update s.indices 181220 (s.indices 181220+s.indices 183048)}

theorem group_scan_enter (body : Program) (s : MachineState) (pc : s.pc = 0)
    (inside : s.indices 181220 < s.indices 180012) :
    execute (groupScan body) 1 s = some {s with pc := 1} := by
  simp [execute,step,groupScan,embedProgram,pc,inside]

theorem group_scan_exit (body : Program) (s : MachineState) (pc : s.pc = 0)
    (outside : s.indices 180012 ≤ s.indices 181220) :
    execute (groupScan body) 1 s = some {s with pc := body.length+1} ∧
      Halted (groupScan body) {s with pc := body.length+1} := by
  simp [execute,step,groupScan,embedProgram,pc,not_lt.mpr outside,Halted,
    List.getElem?_append,Nat.add_comm]

theorem group_scan_body (body : Program) (s f : MachineState) (t : ℕ)
    (pc : s.pc = 0) (run : execute body t s = some f) (halt : Halted body f) :
    execute (groupScan body) t {s with pc := 1} = some (relocateState 1 f) ∧
      (groupScan body)[(relocateState 1 f).pc]? = some (.indexAdd 181220 181220 183048 0) := by
  have trace := embedProgram_execute [.indexBranchLT 181220 180012 1 (body.length+1)] body [.halt]
    (.indexAdd 181220 181220 183048 0) t s f run
  have stop := embedProgram_halt_target [.indexBranchLT 181220 180012 1 (body.length+1)] body [.halt]
    (.indexAdd 181220 181220 183048 0) f halt
  simpa only [groupScan,List.length_singleton,relocateState,pc,Nat.add_zero] using And.intro trace stop

theorem group_scan_return (body : Program) (s : MachineState)
    (instruction : (groupScan body)[s.pc]? = some (.indexAdd 181220 181220 183048 0)) :
    execute (groupScan body) 1 s = some (afterGroup s) := by
  simp [execute,step,instruction,afterGroup]

theorem after_group_index_frame (s : MachineState) (k : ℕ) (other : k ≠ 181220) :
    (afterGroup s).indices k = s.indices k := by simp [afterGroup,Function.update_of_ne other]

end NLARootBatch.GroupDriver
end
