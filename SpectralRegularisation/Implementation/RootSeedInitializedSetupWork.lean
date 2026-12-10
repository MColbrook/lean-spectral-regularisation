module

public import SpectralRegularisation.Implementation.RootSeedInitializedProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi 61000 (by constructor <;> omega)).trans h.count
  · exact (hi 61001 (by constructor <;> omega)).trans h.abase
  · exact (hi 61002 (by constructor <;> omega)).trans h.hbase
  · exact (hi 61003 (by constructor <;> omega)).trans h.ubase
  · exact (hi 61004 (by constructor <;> omega)).trans h.vbase
  · exact (hi 61005 (by constructor <;> omega)).trans h.kbase
  · exact (hi 61006 (by constructor <;> omega)).trans h.wbase
  · exact (hi 61007 (by constructor <;> omega)).trans h.xbase
  · exact (hi 61008 (by constructor <;> omega)).trans h.ybase
  · exact (hi 61009 (by constructor <;> omega)).trans h.zero

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ => rfl)

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_low (s : MachineState) (i : ℕ) (hi : i < 61000) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, 61000 ≤ destination a :=by
    simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem capture_high (s : MachineState) (i : ℕ) (hi : 61100 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ captureAssignments, destination a ≤ 61009 :=by
    simp [captureAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 10 s=some (run captureAssignments s) ∧
      Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [copyAHAssignments,identityUAssignments,copyUVAssignments,
      reductionAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 61100 ≤ i) :
    (run args s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ args, destination a ≤ 61010 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl <;>
      simp [copyAHAssignments,identityUAssignments,copyUVAssignments,
        reductionAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment)
    (hArgs : args ∈ [copyAHAssignments,identityUAssignments,copyUVAssignments,
      reductionAssignments,restoreAssignments]) : Cache initial (run args s) :=by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 61000 ∨ destination a=61010 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl <;>
      simp [copyAHAssignments,identityUAssignments,copyUVAssignments,
        reductionAssignments,restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  unfold cacheIndex at hi
  omega

theorem copyAH_execute (s : MachineState) (hpc : s.pc=0) :
    execute copyAHSetupProgram 4 s=some (run copyAHAssignments s) ∧
      Halted copyAHSetupProgram (run copyAHAssignments s) :=by
  have h:=program_correct copyAHAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem identityU_execute (s : MachineState) (hpc : s.pc=0) :
    execute identityUSetupProgram 2 s=some (run identityUAssignments s) ∧
      Halted identityUSetupProgram (run identityUAssignments s) :=by
  have h:=program_correct identityUAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem copyUV_execute (s : MachineState) (hpc : s.pc=0) :
    execute copyUVSetupProgram 3 s=some (run copyUVAssignments s) ∧
      Halted copyUVSetupProgram (run copyUVAssignments s) :=by
  have h:=program_correct copyUVAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem reduction_setup_state {initial s : MachineState} (h : Cache initial s)
    (hbits : s.indices 61010=chosenBits (initial.indices 0)) (hpc : s.pc=0) :
    run reductionAssignments s=reductionState initial s :=by
  simp [reductionAssignments,run,applyAssignment,destination,value,reductionState,
    h.count,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.xbase,h.ybase,h.zero,hbits,hpc]

theorem reduction_setup_execute {initial s : MachineState} (h : Cache initial s)
    (hbits : s.indices 61010=chosenBits (initial.indices 0)) (hpc : s.pc=0) :
    execute reductionSetupProgram 9 s=some (reductionState initial s) ∧
      Halted reductionSetupProgram (reductionState initial s) :=by
  have he:=program_correct reductionAssignments s hpc
  rw [reduction_setup_state h hbits hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem restore_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run restoreAssignments s=restoredState initial s :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,restoredState,
    h.count,h.abase,h.hbase,h.ubase,h.vbase,h.kbase,h.wbase,h.xbase,h.ybase,h.zero,hpc]

theorem restore_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute restoreProgram 9 s=some (restoredState initial s) ∧
      Halted restoreProgram (restoredState initial s) :=by
  have he:=program_correct restoreAssignments s hpc
  rw [restore_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem eta_execute (s : MachineState) (hpc : s.pc=0) :
    execute etaSetupProgram 2 s=some (etaState s) ∧ Halted etaSetupProgram (etaState s) :=by
  constructor
  · simp [execute,step,etaSetupProgram,etaState,hpc,Function.update_apply]
  · rfl

theorem eta_fields (s : MachineState) :
    (etaState s).memory=s.memory ∧ (etaState s).indices=s.indices ∧
    (etaState s).registers 88=s.registers 89/128 ∧
    (∀r, 89 ≤ r → (etaState s).registers r=s.registers r) :=by
  refine ⟨rfl,rfl,by simp [etaState,div_eq_mul_inv],?_⟩
  intro r hr
  simp [etaState,Function.update_apply,show r ≠ 88 by omega,show r ≠ 0 by omega]

end NLARootSeedInitializedMachine
end
