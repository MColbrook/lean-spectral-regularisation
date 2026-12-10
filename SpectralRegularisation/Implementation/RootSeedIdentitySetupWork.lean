module

public import SpectralRegularisation.Implementation.RootSeedIdentityProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedIdentityMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  exact ⟨(hi 60500 (by constructor <;> omega)).trans h.count,
    (hi 60501 (by constructor <;> omega)).trans h.base,
    (hi 60502 (by constructor <;> omega)).trans h.zero⟩

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ => rfl)

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 3 s=some (run captureAssignments s) ∧ Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨by simpa only [captureProgram,show captureAssignments.length=3 by rfl] using h.1,
    by simpa only [captureProgram] using h.2.1⟩

theorem capture_high (s : MachineState) (i : ℕ) (hi : 60600 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  have hd : ∀a ∈ captureAssignments, destination a ≤ 60502 :=by simp [captureAssignments,destination]
  apply run_index_outside
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem fillSetup_execute (s : MachineState) (hpc : s.pc=0) :
    execute fillSetupProgram 4 s=some (fillSetupState s) ∧ Halted fillSetupProgram (fillSetupState s) :=by
  constructor
  · simp [execute,step,fillSetupProgram,fillSetupState,hpc,Function.update_apply]
  · rfl

theorem fillSetup_values {initial s : MachineState} (h : Cache initial s) :
    (fillSetupState s).indices 0=initial.indices 0*initial.indices 0 ∧
    (fillSetupState s).indices 16=initial.indices 16 ∧
    (⟨(fillSetupState s).registers 8,(fillSetupState s).registers 9⟩:ℂ)=0 :=by
  simp [fillSetupState,Function.update_apply,h.count,h.base,h.zero] <;> rfl

theorem fillSetup_frame (s : MachineState) :
    (fillSetupState s).memory=s.memory ∧
    (∀i, 18 ≤ i → (fillSetupState s).indices i=s.indices i) ∧
    (∀r, 10 ≤ r → (fillSetupState s).registers r=s.registers r) :=by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [fillSetupState,Function.update_apply,show i ≠ 0 by omega,show i ≠ 16 by omega]
  · intro r hr
    simp [fillSetupState,Function.update_apply,show r ≠ 8 by omega,show r ≠ 9 by omega]

theorem fillSetup_cache {initial s : MachineState} (h : Cache initial s) : Cache initial (fillSetupState s) :=by
  exact h.preserved (fun i hi => (fillSetup_frame s).2.1 i (by unfold cacheIndex at hi;omega))

theorem setters_high (args : List Assignment) (hArgs : args ∈ [diagonalAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 18 ≤ i) : (run args s).indices i=s.indices i :=by
  have hd : ∀a ∈ args, destination a ≤ 17 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl <;> simp [diagonalAssignments,restoreAssignments,destination]
  apply run_index_outside
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment) (hArgs : args ∈ [diagonalAssignments,restoreAssignments]) : Cache initial (run args s) :=by
  exact h.preserved (fun i hi => setters_high args hArgs s i (by unfold cacheIndex at hi;omega))

theorem diagonal_values {initial s : MachineState} (h : Cache initial s) :
    (run diagonalAssignments s).indices 0=initial.indices 0 ∧
    (run diagonalAssignments s).indices 1=0 ∧ (run diagonalAssignments s).indices 17=initial.indices 16 :=by
  simp [diagonalAssignments,run,applyAssignment,destination,value,h.count,h.base,h.zero]

theorem restore_values {initial s : MachineState} (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 16=initial.indices 16 :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,h.count,h.base,h.zero]

theorem diagonal_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute diagonalSetupProgram 3 s=some (run diagonalAssignments s) ∧ Halted diagonalSetupProgram (run diagonalAssignments s) :=by
  have h:=program_correct diagonalAssignments s hpc
  exact ⟨by simpa only [diagonalSetupProgram,show diagonalAssignments.length=3 by rfl] using h.1,
    by simpa only [diagonalSetupProgram] using h.2.1⟩

theorem restore_execute (s : MachineState) (hpc : s.pc=0) :
    execute restoreProgram 2 s=some (run restoreAssignments s) ∧ Halted restoreProgram (run restoreAssignments s) :=by
  have h:=program_correct restoreAssignments s hpc
  exact ⟨by simpa only [restoreProgram,show restoreAssignments.length=2 by rfl] using h.1,
    by simpa only [restoreProgram] using h.2.1⟩

end NLARootSeedIdentityMachine
end
