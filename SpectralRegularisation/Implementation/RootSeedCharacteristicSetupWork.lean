module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi 65000 (by constructor <;> omega)).trans h.count
  · exact (hi 65001 (by constructor <;> omega)).trans h.abase
  · exact (hi 65002 (by constructor <;> omega)).trans h.hbase
  · exact (hi 65003 (by constructor <;> omega)).trans h.ubase
  · exact (hi 65004 (by constructor <;> omega)).trans h.vbase
  · exact (hi 65005 (by constructor <;> omega)).trans h.kbase
  · exact (hi 65006 (by constructor <;> omega)).trans h.wbase
  · exact (hi 65007 (by constructor <;> omega)).trans h.xbase
  · exact (hi 65008 (by constructor <;> omega)).trans h.ybase
  · exact (hi 65009 (by constructor <;> omega)).trans h.bbase
  · exact (hi 65010 (by constructor <;> omega)).trans h.cbase
  · exact (hi 65011 (by constructor <;> omega)).trans h.ebase
  · exact (hi 65012 (by constructor <;> omega)).trans h.pbase
  · exact (hi 65013 (by constructor <;> omega)).trans h.zero
  · exact (hi 65014 (by constructor <;> omega)).trans h.two

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ => rfl)

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value,coefficientBase,tableBase] <;> ring

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 18 s=some (run captureAssignments s) ∧
      Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem capture_low (s : MachineState) (i : ℕ) (hi : i < 65000) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, 65000 ≤ destination a :=by simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem capture_high (s : MachineState) (i : ℕ) (hi : 65100 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, destination a ≤ 65014 :=by simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment) (hArgs : args ∈ [productAssignments,monicAssignments,restoreAssignments]) :
    Cache initial (run args s) :=by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 63100 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl <;> simp [productAssignments,monicAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  unfold cacheIndex at hi
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [productAssignments,monicAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 63100 ≤ i) :
    (run args s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 63100 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl <;> simp [productAssignments,monicAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem product_values {initial s : MachineState} (h : Cache initial s) :
    (run productAssignments s).indices 47000=initial.indices 0 ∧
    (run productAssignments s).indices 47001=1 ∧
    (run productAssignments s).indices 47002=initial.indices 24 ∧
    (run productAssignments s).indices 47003=initial.indices 22 ∧
    (run productAssignments s).indices 47004=coefficientBase initial :=by
  simp [productAssignments,run,applyAssignment,destination,value,
    h.count,h.cbase,h.ybase,h.ebase,h.zero]

theorem monic_values {initial s : MachineState} (h : Cache initial s) :
    (run monicAssignments s).indices 0=initial.indices 0 ∧
    (run monicAssignments s).indices 15=coefficientBase initial ∧
    (run monicAssignments s).indices 16=tableBase initial :=by
  simp [monicAssignments,run,applyAssignment,destination,value,h.count,h.ebase,h.pbase,h.zero]

theorem product_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute productSetupProgram 5 s=some (run productAssignments s) ∧
      Halted productSetupProgram (run productAssignments s) :=by
  have h:=program_correct productAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem monic_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute monicSetupProgram 3 s=some (run monicAssignments s) ∧
      Halted monicSetupProgram (run monicAssignments s) :=by
  have h:=program_correct monicAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem restore_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run restoreAssignments s=restoredState initial s :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,restoredState,
    h.count,h.abase,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.xbase,h.ybase,h.bbase,h.cbase,
    h.ebase,h.pbase,h.zero,hpc]

theorem restore_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute restoreProgram 13 s=some (restoredState initial s) ∧
      Halted restoreProgram (restoredState initial s) :=by
  have he:=program_correct restoreAssignments s hpc
  rw [restore_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

end NLARootSeedCharacteristicMachine
end
