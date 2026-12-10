module

/- Attributed source port of BatchedCoreHalfSwapControlWork; original pinned source SHA256 4c70cb1c670c19e7e189228a0347ff8a80378b3b752fed600cc6d9056ffa4f8e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreHalfSwapProgram NLAFFTClientBatchedCoreHalfSwapData

theorem setup_execute (E h source output : ℕ) (s : MachineState)
    (hpc : s.pc=address 0) (hE : s.indices 0=E) (hh : s.indices 1=h)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute swapProgram 10 s=some t ∧ t.pc=address 1 ∧
      Invariant E h source output s 0 t := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh',hp⟩ := program_correct setupAssignments initial rfl
  have hExec := execute_call 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hpc setupAssignments.length he hh'
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_,?_⟩
  · rcases setup_cached E h source output initial hE hh hSource hOutput with
      ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  · intro row hr
    omega
  · intro z hz
    exact congrFun (run_memory setupAssignments initial) z
  · intro i hi
    change (run setupAssignments initial).indices i=s.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  · intro i hi
    exact congrFun (run_reals setupAssignments initial) i

theorem advance_execute (E h source output row : ℕ) (s : MachineState)
    (hpc : s.pc=address 6) (hc : Cached E h source output row s) :
    ∃ t, execute swapProgram 2 s=some t ∧
      swapProgram[t.pc]?=some (.indexAdd 12304 12304 12306 (address 1)) ∧
      t.indices 12304=row ∧ t.indices 12300=E ∧ t.indices 12306=1 ∧
      Cached E h source output (row+1) (countedLoopBump t 12304 12306 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 12400 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run advanceAssignments initial
  have hStart : relocateState (beforeBlocks 6).length initial=s := by
    cases s
    simp_all only [initial,relocateState,beforeBlocks_length 6 (by decide),Nat.add_zero]
  obtain ⟨he,hh',hp⟩ := program_correct advanceAssignments initial rfl
  have hExec := embedProgram_execute (beforeBlocks 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks 6)
    (.indexAdd 12304 12304 12306 (address 1)) advanceAssignments.length initial u he
  rw [hStart,←program_at_advance,beforeBlocks_length 6 (by decide)] at hExec
  have hAt := embedProgram_halt_target (beforeBlocks 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks 6)
    (.indexAdd 12304 12304 12306 (address 1)) u hh'
  rw [←program_at_advance,beforeBlocks_length 6 (by decide)] at hAt
  refine ⟨relocateState (address 6) u,by simpa [advanceAssignments] using hExec,hAt,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.counter
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.entries
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.one
  · exact advance_cached E h source output row initial (cached_pc E h source output row 0 s hc)
  · exact run_memory advanceAssignments initial
  · exact run_reals advanceAssignments initial
  · intro i hi
    change (run advanceAssignments initial).indices i=s.indices i
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega

end NLAFFTClientBatchedCoreHalfSwapControl
