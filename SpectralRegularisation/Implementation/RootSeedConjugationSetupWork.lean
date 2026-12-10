module

public import SpectralRegularisation.Implementation.RootSeedConjugationProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi 62000 (by constructor <;> omega)).trans h.count
  · exact (hi 62001 (by constructor <;> omega)).trans h.hbase
  · exact (hi 62002 (by constructor <;> omega)).trans h.ubase
  · exact (hi 62003 (by constructor <;> omega)).trans h.vbase
  · exact (hi 62004 (by constructor <;> omega)).trans h.kbase
  · exact (hi 62005 (by constructor <;> omega)).trans h.wbase
  · exact (hi 62006 (by constructor <;> omega)).trans h.bbase
  · exact (hi 62007 (by constructor <;> omega)).trans h.zero

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ => rfl)

theorem Cache.kernel {initial s f : MachineState} (h : Cache initial s)
    (hf : NLARootSeedKrylovMachine.KernelFrame s f) : Cache initial f :=
  h.preserved (fun i hi => hf.indices i (by unfold cacheIndex at hi;omega))

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 8 s=some (run captureAssignments s) ∧
      Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem capture_high (s : MachineState) (i : ℕ) (hi : 62100 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, destination a ≤ 62007 :=by
    simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment)
    (hArgs : args ∈ [firstAssignments,secondAssignments,thirdAssignments,restoreAssignments]) :
    Cache initial (run args s) :=by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 62000 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [firstAssignments,secondAssignments,thirdAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  unfold cacheIndex at hi
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [firstAssignments,secondAssignments,thirdAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 62100 ≤ i) :
    (run args s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 62000 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [firstAssignments,secondAssignments,thirdAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem first_values {initial s : MachineState} (h : Cache initial s) :
    (run firstAssignments s).indices 47000=initial.indices 0 ∧
    (run firstAssignments s).indices 47001=initial.indices 0 ∧
    (run firstAssignments s).indices 47002=initial.indices 17 ∧
    (run firstAssignments s).indices 47003=initial.indices 15 ∧
    (run firstAssignments s).indices 47004=initial.indices 19 :=by
  simp [firstAssignments,run,applyAssignment,destination,value,
    h.count,h.vbase,h.hbase,h.wbase,h.zero]

theorem second_values {initial s : MachineState} (h : Cache initial s) :
    (run secondAssignments s).indices 47000=initial.indices 0 ∧
    (run secondAssignments s).indices 47001=initial.indices 0 ∧
    (run secondAssignments s).indices 47002=initial.indices 19 ∧
    (run secondAssignments s).indices 47003=initial.indices 16 ∧
    (run secondAssignments s).indices 47004=initial.indices 20 :=by
  simp [secondAssignments,run,applyAssignment,destination,value,
    h.count,h.wbase,h.ubase,h.bbase,h.zero]

theorem third_values {initial s : MachineState} (h : Cache initial s) :
    (run thirdAssignments s).indices 47000=initial.indices 0 ∧
    (run thirdAssignments s).indices 47001=initial.indices 0 ∧
    (run thirdAssignments s).indices 47002=initial.indices 17 ∧
    (run thirdAssignments s).indices 47003=initial.indices 18 ∧
    (run thirdAssignments s).indices 47004=initial.indices 19 :=by
  simp [thirdAssignments,run,applyAssignment,destination,value,
    h.count,h.vbase,h.kbase,h.wbase,h.zero]

theorem restore_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run restoreAssignments s=restoredState initial s :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,restoredState,
    h.count,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.bbase,h.zero,hpc]

theorem restore_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute restoreProgram 7 s=some (restoredState initial s) ∧
      Halted restoreProgram (restoredState initial s) :=by
  have he:=program_correct restoreAssignments s hpc
  rw [restore_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

end NLARootSeedConjugationMachine
end
