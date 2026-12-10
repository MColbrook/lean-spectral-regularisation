module

public import SpectralRegularisation.Implementation.RootSeedBasisProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi 63000 (by constructor <;> omega)).trans h.count
  · exact (hi 63001 (by constructor <;> omega)).trans h.abase
  · exact (hi 63002 (by constructor <;> omega)).trans h.hbase
  · exact (hi 63003 (by constructor <;> omega)).trans h.ubase
  · exact (hi 63004 (by constructor <;> omega)).trans h.vbase
  · exact (hi 63005 (by constructor <;> omega)).trans h.kbase
  · exact (hi 63006 (by constructor <;> omega)).trans h.wbase
  · exact (hi 63007 (by constructor <;> omega)).trans h.xbase
  · exact (hi 63008 (by constructor <;> omega)).trans h.ybase
  · exact (hi 63009 (by constructor <;> omega)).trans h.bbase
  · exact (hi 63010 (by constructor <;> omega)).trans h.cbase
  · exact (hi 63011 (by constructor <;> omega)).trans h.zero

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ => rfl)

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 12 s=some (run captureAssignments s) ∧
      Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem capture_low (s : MachineState) (i : ℕ) (hi : i < 63000) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, 63000 ≤ destination a :=by
    simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem capture_high (s : MachineState) (i : ℕ) (hi : 63100 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, destination a ≤ 63011 :=by
    simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment)
    (hArgs : args ∈ [conjugationAssignments,vectorAssignments,inverseAssignments,restoreAssignments]) :
    Cache initial (run args s) :=by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 63000 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [conjugationAssignments,vectorAssignments,inverseAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  unfold cacheIndex at hi
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [conjugationAssignments,vectorAssignments,inverseAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 63100 ≤ i) :
    (run args s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 63000 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [conjugationAssignments,vectorAssignments,inverseAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem conjugation_setup_state {initial s : MachineState} (h : Cache initial s)
    (hpc : s.pc=0) : run conjugationAssignments s=conjugationState initial s :=by
  simp [conjugationAssignments,run,applyAssignment,destination,value,conjugationState,
    h.count,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.bbase,h.zero,hpc]

theorem conjugation_setup_execute {initial s : MachineState} (h : Cache initial s)
    (hpc : s.pc=0) :
    execute conjugationSetupProgram 7 s=some (conjugationState initial s) ∧
      Halted conjugationSetupProgram (conjugationState initial s) :=by
  have he:=program_correct conjugationAssignments s hpc
  rw [conjugation_setup_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem conjugation_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (conjugationState initial s) :=by
  apply h.preserved
  intro i hi
  simp [conjugationState,Function.update_apply,
    show i ≠ 0 by unfold cacheIndex at hi;omega,
    show i ≠ 15 by unfold cacheIndex at hi;omega,
    show i ≠ 16 by unfold cacheIndex at hi;omega,
    show i ≠ 17 by unfold cacheIndex at hi;omega,
    show i ≠ 18 by unfold cacheIndex at hi;omega,
    show i ≠ 19 by unfold cacheIndex at hi;omega,
    show i ≠ 20 by unfold cacheIndex at hi;omega]

theorem vector_values {initial s : MachineState} (h : Cache initial s) :
    (run vectorAssignments s).indices 47000=initial.indices 0 ∧
    (run vectorAssignments s).indices 47001=1 ∧
    (run vectorAssignments s).indices 47002=initial.indices 18 ∧
    (run vectorAssignments s).indices 47003=initial.indices 21 ∧
    (run vectorAssignments s).indices 47004=initial.indices 22 :=by
  simp [vectorAssignments,run,applyAssignment,destination,value,
    h.count,h.vbase,h.xbase,h.ybase,h.zero]

theorem inverse_values {initial s : MachineState} (h : Cache initial s) :
    (run inverseAssignments s).indices 1300=initial.indices 0 ∧
    (run inverseAssignments s).indices 1301=initial.indices 20 ∧
    (run inverseAssignments s).indices 1302=initial.indices 24 :=by
  simp [inverseAssignments,run,applyAssignment,destination,value,h.count,h.wbase,h.cbase,h.zero]

theorem vector_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute vectorSetupProgram 5 s=some (run vectorAssignments s) ∧
      Halted vectorSetupProgram (run vectorAssignments s) :=by
  have he:=program_correct vectorAssignments s hpc
  exact ⟨he.1,he.2.1⟩

theorem inverse_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute inverseSetupProgram 3 s=some (run inverseAssignments s) ∧
      Halted inverseSetupProgram (run inverseAssignments s) :=by
  have he:=program_correct inverseAssignments s hpc
  exact ⟨he.1,he.2.1⟩

theorem restore_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run restoreAssignments s=restoredState initial s :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,restoredState,
    h.count,h.abase,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.xbase,h.ybase,h.bbase,h.cbase,h.zero,hpc]

theorem restore_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute restoreProgram 11 s=some (restoredState initial s) ∧
      Halted restoreProgram (restoredState initial s) :=by
  have he:=program_correct restoreAssignments s hpc
  rw [restore_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

end NLARootSeedBasisMachine
end
