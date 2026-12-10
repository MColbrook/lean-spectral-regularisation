module

public import SpectralRegularisation.Implementation.RootFirstChildCopyTraceWork

@[expose] public section

/-! Same-code syntactic metadata frames for the already derived first-copy
chain. No array, child result or future trace is a machine input. Original
copy source/objects and all four execution proofs remain unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstChildCopyMetadata
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootRecursiveCoreProgram

def protectedIndices : List ℕ :=
  [33300,33301,33302,33303,33304,33305,33309,33310,32009,32011,33511,33512]

theorem copy_keeps_metadata (i : ℕ) (hi : i∈protectedIndices) :
    programKeepsIndex NLARootFirstChildCopy.copyProgram i := by
  simp only [protectedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold programKeepsIndex <;> decide

theorem trace_metadata (initial output : MachineState) (ticks : ℕ)
    (trace : ChainExecution firstCopySources initial ticks output) :
    ∀ i∈protectedIndices,output.indices i=initial.indices i := by
  have h:=chainExecution_compile trace [] [.halt] 66
  have hNonempty : firstCopySources≠[] := by simp [firstCopySources]
  have hRun : execute NLARootFirstChildCopy.copyProgram ticks {initial with pc:=0}=some {output with pc:=66} := by
    simpa only [NLARootFirstChildCopy.copyProgram,List.length_nil,List.nil_append,if_neg hNonempty] using h
  intro i hi
  exact execute_keeps_index NLARootFirstChildCopy.copyProgram i ticks {initial with pc:=0} {output with pc:=66}
    (copy_keeps_metadata i hi) hRun

theorem chain_initial_pc (sources : List Program) (hSources : sources≠[])
    (initial output : MachineState) (ticks pc : ℕ)
    (trace : ChainExecution sources {initial with pc:=pc} ticks output) :
    ChainExecution sources initial ticks output := by
  cases sources with
  | nil => exact False.elim (hSources rfl)
  | cons source rest =>
    cases trace with
    | cons source rest initial middle output t u hRun hHalt tail =>
      exact ChainExecution.cons source rest _ middle output t u hRun hHalt tail

end NLARootFirstChildCopyMetadata
end
