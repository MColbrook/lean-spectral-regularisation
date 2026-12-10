module

public import SpectralRegularisation.Implementation.FastL1RecordMergeDataWork

@[expose] public section

/-! Literal guard instructions of the record merge. No comparison or
termination oracle is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeGuard
open DeterministicSpectralRegularisation NLAFastL1RecordMergeMachine

theorem exhausted_execute (s : MachineState) (hp : s.pc=12)
    (h : s.indices 114335 ≤ s.indices 114336) :
    execute mergeProgram 1 s=some {s with pc:=46} := by
  simp [execute,step,mergeProgram,hp,not_lt_of_ge h]

theorem right_only_execute (s : MachineState) (hp : s.pc=12)
    (hMore : s.indices 114336<s.indices 114335)
    (hLeft : s.indices 114333 ≤ s.indices 114330) :
    execute mergeProgram 2 s=some {s with pc:=32} := by
  simp [execute,step,mergeProgram,hp,hMore,not_lt_of_ge hLeft]

theorem left_only_execute (s : MachineState) (hp : s.pc=12)
    (hMore : s.indices 114336<s.indices 114335)
    (hLeft : s.indices 114330<s.indices 114333)
    (hRight : s.indices 114334 ≤ s.indices 114331) :
    execute mergeProgram 3 s=some {s with pc:=30} := by
  simp [execute,step,mergeProgram,hp,hMore,hLeft,not_lt_of_ge hRight]

theorem both_execute (s : MachineState) (hp : s.pc=12)
    (hMore : s.indices 114336<s.indices 114335)
    (hLeft : s.indices 114330<s.indices 114333)
    (hRight : s.indices 114331<s.indices 114334) :
    execute mergeProgram 3 s=some {s with pc:=15} := by
  simp [execute,step,mergeProgram,hp,hMore,hLeft,hRight]

end NLAFastL1RecordMergeGuard
end
