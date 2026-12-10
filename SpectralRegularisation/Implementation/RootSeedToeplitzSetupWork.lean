module

public import SpectralRegularisation.Implementation.RootSeedToeplitzProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i,66000 ≤ i → i ≤ 66005 → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi _ (by decide) (by decide)).trans h.count
  · exact (hi _ (by decide) (by decide)).trans h.source
  · exact (hi _ (by decide) (by decide)).trans h.target
  · exact (hi _ (by decide) (by decide)).trans h.zero
  · exact (hi _ (by decide) (by decide)).trans h.one
  · exact (hi _ (by decide) (by decide)).trans h.two

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} :=h.preserved (fun _ _ _ => rfl)

theorem Cache.kernel {initial s f : MachineState} (h : Cache initial s)
    (hf : NLARootSeedKrylovMachine.KernelFrame s f) : Cache initial f :=
  h.preserved (fun i hi _ => hf.indices i (by omega))

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_counter (s : MachineState) :
    (run captureAssignments s).indices 66006=0 :=by
  simp [captureAssignments,run,applyAssignment,destination,value]

theorem setters_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment) (hArgs : args ∈ [rowAssignments,advanceAssignments,restoreAssignments]) :
    Cache initial (run args s) :=by
  apply h.preserved
  intro i hi hj
  apply run_index_outside
  have hd : ∀a ∈ args,destination a ∈ [0,15,16,66006,66010] :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl <;> simp [rowAssignments,advanceAssignments,restoreAssignments,destination]
  intro a ha heq
  have hh:=hd a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [rowAssignments,advanceAssignments,restoreAssignments,captureAssignments])
    (s : MachineState) (i : ℕ) (hi : 66100 ≤ i) :
    (run args s).indices i=s.indices i :=by
  apply run_index_outside
  have hd : ∀a ∈ args,destination a ≤ 66010 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [rowAssignments,advanceAssignments,restoreAssignments,captureAssignments,destination]
  intro a ha heq
  have hh:=hd a ha
  omega

theorem row_values {initial s : MachineState} (h : Cache initial s) (j : ℕ)
    (hj : s.indices 66006=j) :
    (run rowAssignments s).indices 0=initial.indices 0-j ∧
    (run rowAssignments s).indices 15=initial.indices 15 ∧
    (run rowAssignments s).indices 16=rowTarget initial j ∧
    (run rowAssignments s).indices 66006=j :=by
  simp [rowAssignments,run,applyAssignment,destination,value,h.count,h.source,h.target,
    h.zero,h.two,hj,rowTarget] <;> ring_nf <;> simp

theorem advance_value {initial s : MachineState} (h : Cache initial s) :
    (run advanceAssignments s).indices 66006=s.indices 66006+1 :=by
  simp [advanceAssignments,run,applyAssignment,destination,value,h.one]

theorem restore_values {initial s : MachineState} (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 15=initial.indices 15 ∧
    (run restoreAssignments s).indices 16=initial.indices 16 :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,h.count,h.source,h.target,h.zero]

def fillSetupState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (s.indices 66000*s.indices 66000)
  let i:=Function.update i 16 (s.indices 66002+s.indices 66003)
  let r:=Function.update s.registers 8 0
  {s with pc:=4,indices:=i,registers:=Function.update r 9 0}

theorem fillSetup_execute (s : MachineState) (hpc : s.pc=0) :
    execute fillSetupProgram 4 s=some (fillSetupState s) ∧ Halted fillSetupProgram (fillSetupState s) :=by
  constructor
  · simp [fillSetupProgram,fillSetupState,execute,step,hpc]
  · rfl

theorem fillSetup_fields (s : MachineState) :
    (fillSetupState s).memory=s.memory ∧
    NLARootSeedKrylovMachine.KernelFrame s (fillSetupState s) ∧
    (fillSetupState s).indices 0=s.indices 66000*s.indices 66000 ∧
    (fillSetupState s).indices 16=s.indices 66002+s.indices 66003 ∧
    (⟨(fillSetupState s).registers 8,(fillSetupState s).registers 9⟩:ℂ)=0 :=by
  refine ⟨rfl,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp [fillSetupState,Function.update,show i≠0 by omega,show i≠16 by omega]
  · intro r hr
    simp [fillSetupState,Function.update,show r≠8 by omega,show r≠9 by omega]
  · simp [fillSetupState]
  · simp [fillSetupState]
  · apply Complex.ext <;> simp [fillSetupState]

end NLARootSeedToeplitzMachine
end
