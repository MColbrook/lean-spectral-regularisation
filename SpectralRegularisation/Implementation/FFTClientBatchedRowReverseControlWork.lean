module

/- Attributed source port of BatchedRowReverseControlWork; original pinned source SHA256 344757f27d2115e07f4da77d7319ad85aee6041c86efa56cfdb99f60ee3053e9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedRowReverseControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedRowReverseProgram NLAFFTClientBatchedRowReverseData

theorem execute_frames (ticks : ℕ) (s t : MachineState) (he : execute rowReverseProgram ticks s=some t) :
    (∀ i, 28160 ≤ i → t.indices i=s.indices i) ∧
    (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices rowReverseProgram 28160 ticks s t index_writes he,
    NLARealRegisterFrames.execute_keeps_large_reals rowReverseProgram 32 ticks s t real_writes he⟩

theorem setup_execute (rows count source output : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=count)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute rowReverseProgram 14 s=some t ∧ t.pc=address 1 ∧
      Invariant rows count source output s 0 t := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · exact cached_transfer rows count source output 0 u _
      (setup_cached rows count source output initial hR hC hSource hOutput)
      (fun _ _ => rfl)
  · intro row hr
    omega
  · intro z hz
    exact congrFun (run_memory setupAssignments initial) z

theorem advance_execute (rows count source output row : ℕ) (s : MachineState)
    (hpc : s.pc=address 4) (hc : Cached rows count source output row s) :
    ∃ t, execute rowReverseProgram 3 s=some t ∧
      rowReverseProgram[t.pc]?=some (.indexAdd 28144 28144 28151 (address 1)) ∧
      t.indices 28144=row ∧ t.indices 28140=rows ∧ t.indices 28151=1 ∧
      Cached rows count source output (row+1)
        (countedLoopBump t 28144 28151 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 28160 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run advanceAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct advanceAssignments initial rfl
  have hExec := execute_call 4 5 (program advanceAssignments) (by decide) rfl s u hpc advanceAssignments.length he hh
  refine ⟨callResult 4 5 u,by simpa [advanceAssignments] using hExec,bump_instruction,?_,?_,?_,?_,
    run_memory advanceAssignments initial,run_reals advanceAssignments initial,(execute_frames _ s _ hExec).1⟩
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.counter_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.rows_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using hc.one_eq
  · have hi := cached_transfer rows count source output row s initial hc (fun _ _ => rfl)
    exact cached_transfer rows count source output (row+1)
      (countedLoopBump u 28144 28151 (address 1)) _
      (advance_cached rows count source output row initial hi) (fun _ _ => rfl)

end NLAFFTClientBatchedRowReverseControl
