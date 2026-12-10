module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointCacheWork

@[expose] public section

/-! Actual initial literals establish the rectangular gather counter.
Every source and destination address remains a genuine original input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowAdjointProgram NLALocalIterationLowAdjointData

theorem initial_cache {rows cols S T D : ℕ} {s : MachineState} (h : Inputs rows cols S T D s) :
    Cache rows cols S T D 0 (run initialAssignments s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [initialAssignments,run,applyAssignment,value,destination,h.rows,h.cols,h.source,h.buffer,h.output]
  all_goals simp [initialAssignments,run,applyAssignment,value,destination]

theorem initial_prefix (rows cols S T D : ℕ) (initial : MachineState) :
    Prefix rows cols S T D 0 initial (run initialAssignments initial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    omega
  · intro a _ _
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi
    apply run_index_outside
    simp [initialAssignments,destination]
    unfold Outside at hi
    omega
  · intro i _
    exact congrFun (run_reals initialAssignments initial) i

end NLALocalIterationLowAdjointInitial
end
