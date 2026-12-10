module

public import SpectralRegularisation.Implementation.RootBatchProcessPrecisionRunWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

/-- The guard checks the sorted rank against the exclusive group end, then advances by one row. Adapted from RootBatchPrecisionGroupLoopCodeWork. -/
def numeratorRowLoop (body : Program) : Program :=
  embedProgram [.indexBranchLT 178101 133021 1 (body.length+1)] body [.halt]
    (.indexAdd 178101 178101 181235 0)

def afterNumeratorRow (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update s.indices 178101 (s.indices 178101+s.indices 181235)}

theorem numerator_loop_enter (body : Program) (s : MachineState) (pc : s.pc = 0)
    (inside : s.indices 178101 < s.indices 133021) :
    execute (numeratorRowLoop body) 1 s = some {s with pc := 1} := by
  simp [execute,step,numeratorRowLoop,embedProgram,pc,inside]

theorem numerator_loop_exit (body : Program) (s : MachineState) (pc : s.pc = 0)
    (outside : s.indices 133021 ≤ s.indices 178101) :
    execute (numeratorRowLoop body) 1 s = some {s with pc := body.length+1} ∧
      Halted (numeratorRowLoop body) {s with pc := body.length+1} := by
  simp [execute,step,numeratorRowLoop,embedProgram,pc,not_lt.mpr outside,Halted,
    List.getElem?_append,Nat.add_comm]

theorem numerator_loop_body (body : Program) (s f : MachineState) (t : ℕ)
    (pc : s.pc = 0) (run : execute body t s = some f) (halt : Halted body f) :
    execute (numeratorRowLoop body) t {s with pc := 1} = some (relocateState 1 f) ∧
      (numeratorRowLoop body)[(relocateState 1 f).pc]? = some (.indexAdd 178101 178101 181235 0) := by
  have trace := embedProgram_execute [.indexBranchLT 178101 133021 1 (body.length+1)] body [.halt]
    (.indexAdd 178101 178101 181235 0) t s f run
  have stop := embedProgram_halt_target [.indexBranchLT 178101 133021 1 (body.length+1)] body [.halt]
    (.indexAdd 178101 178101 181235 0) f halt
  simpa only [numeratorRowLoop,List.length_singleton,relocateState,pc,Nat.add_zero] using And.intro trace stop

theorem numerator_loop_return (body : Program) (s : MachineState)
    (instruction : (numeratorRowLoop body)[s.pc]? = some (.indexAdd 178101 178101 181235 0)) :
    execute (numeratorRowLoop body) 1 s = some (afterNumeratorRow s) := by
  simp [execute,step,instruction,afterNumeratorRow]

theorem after_numerator_index_frame (s : MachineState) (k : ℕ) (other : k ≠ 178101) :
    (afterNumeratorRow s).indices k = s.indices k := by simp [afterNumeratorRow,Function.update_of_ne other]

end NLARootBatch.ReferenceTransport
end
