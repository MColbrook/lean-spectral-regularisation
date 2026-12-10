module

public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryLoopWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryInitWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.OccupiedGroups NLAFastL1RecordMemory

def buildPrecisionDirectory : Program := sequenceProgram (program directoryInit)
  (precisionGroupLoop processPrecisionRun)

theorem initial_directory_cursor {N : ℕ} (level : Fin N → ℕ) : directoryCursor level 0 = 0 := by
  by_cases occupied : 0 < groupCount level
  · rw [directoryCursor,dif_pos occupied]
    exact first_run_start level occupied
  · have empty : N = 0 := by
      by_contra positive
      exact occupied (nonempty_groups level (Nat.pos_of_ne_zero positive))
    rw [directoryCursor,dif_neg occupied,empty]

/-- A fixed program allocates, discovers and writes all occupied precision
groups from the actual sorted words. No group count or boundaries are input. -/
theorem build_directory {N : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (a : MachineState) (pc : a.pc = 0) (count : a.indices 114310 = N)
    (room : a.indices 114352+3*N ≤ a.indices 31)
    (words : ∀ i : Fin N, a.memory (a.indices 114352+3*i.val) = -(level i : ℝ) ∧
      a.memory (a.indices 114352+3*i.val+2) = ((2^(level i) : ℕ) : ℝ)) :
    ∃ ticks f, execute buildPrecisionDirectory ticks a = some f ∧ Halted buildPrecisionDirectory f ∧
      DirectoryComplete level (a.indices 31) (a.indices 31+5*N) a.memory f ∧
      f.indices 180013 = a.indices 31 ∧ ticks ≤ 128*(N+1)^2 := by
  obtain ⟨m,first,halt,mem,regs,nword,source,one,three,cursor,group,dir,front,indices⟩ :=
    initialize_precision_directory a pc
  rw [count] at nword front
  let m0 := {m with pc := 0}
  have ready : DirectoryProgress level (a.indices 114352) (a.indices 31) (a.indices 31+5*N) a.memory 0 m0 := by
    refine ⟨rfl,nword,source,one,three,group,dir,?_,?_,?_,front⟩
    · rw [initial_directory_cursor]
      exact cursor
    · intro g no
      omega
    · intro j _
      exact congrFun mem j
  obtain ⟨ticks,f,second,stop,complete,clock⟩ := directory_from_ready level descending a.memory room words m0 ready
  have preserves : programKeepsIndex (precisionGroupLoop processPrecisionRun) 180013 := by
    unfold programKeepsIndex
    decide +kernel
  have pointer : f.indices 180013 = a.indices 31 :=
    (execute_keeps_index _ _ _ _ _ preserves second).trans dir
  refine ⟨_,_,execute_sequence _ _ _ _ _ 11 ticks first halt second,halted_sequence _ _ _ stop,?_,pointer,?_⟩
  · exact ⟨complete.count,complete.cursor,complete.rows,complete.memory,complete.frontier⟩
  · nlinarith only [clock,Nat.zero_le N,Nat.zero_le (N^2)]

theorem directory_from_sorted_records {N : ℕ} (level : Fin N → ℕ)
    (a : MachineState) (pc : a.pc = 0) (count : a.indices 114310 = N)
    (room : a.indices 114352+3*N ≤ a.indices 31)
    (stored : ReadsRows a.memory (a.indices 114352) (sortedPrecisionRecords level)) :
    ∃ ticks f, execute buildPrecisionDirectory ticks a = some f ∧ Halted buildPrecisionDirectory f ∧
      DirectoryComplete (orderedLevel level) (a.indices 31) (a.indices 31+5*N) a.memory f ∧
      f.indices 180013 = a.indices 31 ∧ ticks ≤ 128*(N+1)^2 := by
  apply build_directory (orderedLevel level) (ordered_level_antitone level) a pc count room
  intro i
  have fields := sorted_precision_fields level a.memory (a.indices 114352) stored i
  exact ⟨fields.1,fields.2.2⟩

def originalGroupLabels {N : ℕ} (level : Fin N → ℕ) :
    (Σ g : Fin (groupCount (orderedLevel level)), Fin (groupSize (orderedLevel level) g)) ≃ Fin N :=
  (contiguousLabels (orderedLevel level) (ordered_level_antitone level)).trans (sortedPermutation level)

theorem original_group_level {N : ℕ} (level : Fin N → ℕ)
    (g : Fin (groupCount (orderedLevel level))) (k : Fin (groupSize (orderedLevel level) g)) :
    level (originalGroupLabels level ⟨g,k⟩) = groupLevel (orderedLevel level) g :=
  column_level (orderedLevel level) (ordered_level_antitone level) g k

theorem sorted_bit_mass {N : ℕ} (level : Fin N → ℕ) :
    ∑ i : Fin N, (2 : ℕ)^(orderedLevel level i) = ∑ i : Fin N, (2 : ℕ)^(level i) :=
  Equiv.sum_comp (sortedPermutation level) (fun i => (2 : ℕ)^(level i))

end NLARootBatch.PrecisionGroups
end
