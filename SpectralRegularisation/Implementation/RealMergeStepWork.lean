module

public import SpectralRegularisation.Implementation.RealMergeDataWork

@[expose] public section

/-! Every branch of one merge iteration, including its guard and counter
increment. The longest path costs eleven machine steps. The subsequent
whole-loop proof derives termination from the remaining input lengths. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeStep
open DeterministicSpectralRegularisation NLARealMergeMachine NLARealMergeData

theorem left_both_step (s : MachineState) (hpc : s.pc=9)
    (hMore : s.indices 7 < s.indices 8)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 3 < s.indices 6)
    (hOne : s.indices 9=1) (hCompare : s.memory (s.indices 2) ≤ s.memory (s.indices 3)) :
    execute mergeProgram 11 s=some (advanceLeft (loadedBoth s)) := by
  have hb : execute mergeProgram 9 {s with pc:=10}=some (leftEmitted (loadedBoth s)) := by
    simpa [leftEmitted,loadedBoth] using
      left_both_execute {s with pc:=10} rfl hLeft hRight hOne hCompare
  have hi:=bump_execute (leftEmitted (loadedBoth s)) rfl (by
    simpa [leftEmitted,loadedBoth] using hOne)
  rw [show (11:ℕ)=1+(9+1) by decide,execute_add,header_execute s hpc hMore,
    Option.bind_some,execute_add,hb,Option.bind_some]
  simpa [advanceLeft,leftEmitted,loadedBoth] using hi

theorem right_both_step (s : MachineState) (hpc : s.pc=9)
    (hMore : s.indices 7 < s.indices 8)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 3 < s.indices 6)
    (hOne : s.indices 9=1) (hCompare : s.memory (s.indices 3) < s.memory (s.indices 2)) :
    execute mergeProgram 11 s=some (advanceRight (loadedBoth s)) := by
  have hb : execute mergeProgram 9 {s with pc:=10}=some (rightEmitted (loadedBoth s)) := by
    simpa [rightEmitted,loadedBoth] using
      right_both_execute {s with pc:=10} rfl hLeft hRight hOne hCompare
  have hi:=bump_execute (rightEmitted (loadedBoth s)) rfl (by
    simpa [rightEmitted,loadedBoth] using hOne)
  rw [show (11:ℕ)=1+(9+1) by decide,execute_add,header_execute s hpc hMore,
    Option.bind_some,execute_add,hb,Option.bind_some]
  simpa [advanceRight,rightEmitted,loadedBoth] using hi

theorem left_only_step (s : MachineState) (hpc : s.pc=9)
    (hMore : s.indices 7 < s.indices 8)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 6 ≤ s.indices 3)
    (hOne : s.indices 9=1) :
    execute mergeProgram 8 s=some (advanceLeft s) := by
  have hb : execute mergeProgram 6 {s with pc:=10}=some (leftEmitted s) := by
    simpa [leftEmitted] using left_only_execute {s with pc:=10} rfl hLeft hRight hOne
  have hi:=bump_execute (leftEmitted s) rfl (by simpa [leftEmitted] using hOne)
  rw [show (8:ℕ)=1+(6+1) by decide,execute_add,header_execute s hpc hMore,
    Option.bind_some,execute_add,hb,Option.bind_some]
  simpa [advanceLeft,leftEmitted] using hi

theorem right_only_step (s : MachineState) (hpc : s.pc=9)
    (hMore : s.indices 7 < s.indices 8) (hLeft : s.indices 5 ≤ s.indices 2)
    (hOne : s.indices 9=1) :
    execute mergeProgram 7 s=some (advanceRight s) := by
  have hb : execute mergeProgram 5 {s with pc:=10}=some (rightEmitted s) := by
    simpa [rightEmitted] using right_only_execute {s with pc:=10} rfl hLeft hOne
  have hi:=bump_execute (rightEmitted s) rfl (by simpa [rightEmitted] using hOne)
  rw [show (7:ℕ)=1+(5+1) by decide,execute_add,header_execute s hpc hMore,
    Option.bind_some,execute_add,hb,Option.bind_some]
  simpa [advanceRight,rightEmitted] using hi

end NLARealMergeStep
end
