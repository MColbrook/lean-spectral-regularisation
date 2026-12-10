module

public import SpectralRegularisation.Implementation.StridedRowCopyDataWork

@[expose] public section

noncomputable section
namespace NLAStridedRowCopyControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAStridedRowCopyProgram NLAStridedRowCopyData

theorem execute_frames (ticks : ℕ) (s t : MachineState) (he : execute rowCopyProgram ticks s=some t) :
    (∀ i, 13300 ≤ i → t.indices i=s.indices i) ∧
    (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices rowCopyProgram 13300 ticks s t index_writes he,
    NLARealRegisterFrames.execute_keeps_large_reals rowCopyProgram 32 ticks s t real_writes he⟩

theorem setup_execute (rows cols sourceStride destinationStride source output : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=sourceStride) (hD : s.indices 3=destinationStride)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute rowCopyProgram 19 s=some t ∧ t.pc=address 1 ∧
      Invariant rows cols sourceStride destinationStride source output s 0 t := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · exact cached_transfer rows cols sourceStride destinationStride source output 0 u _
      (setup_cached rows cols sourceStride destinationStride source output initial hR hC hS hD hSource hOutput)
      (fun _ _ => rfl)
  · intro row hr
    omega
  · intro z hz
    exact congrFun (run_memory setupAssignments initial) z

theorem advance_execute (rows cols sourceStride destinationStride source output row : ℕ) (s : MachineState)
    (hpc : s.pc=address 4) (hc : Cached rows cols sourceStride destinationStride source output row s) :
    ∃ t, execute rowCopyProgram 3 s=some t ∧
      rowCopyProgram[t.pc]?=some (.indexAdd 13206 13206 13210 (address 1)) ∧
      t.indices 13206=row ∧ t.indices 13200=rows ∧ t.indices 13210=1 ∧
      Cached rows cols sourceStride destinationStride source output (row+1)
        (countedLoopBump t 13206 13210 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 13300 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run advanceAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct advanceAssignments initial rfl
  have hExec := execute_call 4 5 (program advanceAssignments) (by decide) rfl s u hpc advanceAssignments.length he hh
  refine ⟨callResult 4 5 u,by simpa [advanceAssignments] using hExec,bump_instruction,?_,?_,?_,?_,
    run_memory advanceAssignments initial,run_reals advanceAssignments initial,(execute_frames _ s _ hExec).1⟩
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.counter_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.rows_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.one_eq
  · have hi := cached_transfer rows cols sourceStride destinationStride source output row s initial hc (fun _ _ => rfl)
    exact cached_transfer rows cols sourceStride destinationStride source output (row+1)
      (countedLoopBump u 13206 13210 (address 1)) _
      (advance_cached rows cols sourceStride destinationStride source output row initial hi) (fun _ _ => rfl)

end NLAStridedRowCopyControl
