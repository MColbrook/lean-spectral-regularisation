module

public import SpectralRegularisation.Implementation.RootSeedPrecisionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute setupProgram 5 s=some (run setupAssignments s) ∧ Halted setupProgram (run setupAssignments s) :=by
  have h:=program_correct setupAssignments s hpc
  exact ⟨by simpa only [setupProgram,show setupAssignments.length=5 by rfl] using h.1,
    by simpa only [setupProgram] using h.2.1⟩

theorem save_execute (s : MachineState) (hpc : s.pc=0) :
    execute saveProgram 1 s=some (run saveAssignments s) ∧ Halted saveProgram (run saveAssignments s) :=by
  have h:=program_correct saveAssignments s hpc
  exact ⟨by simpa only [saveProgram,show saveAssignments.length=1 by rfl] using h.1,
    by simpa only [saveProgram] using h.2.1⟩

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 105=targetQ (s.indices 0) ∧
    (run setupAssignments s).indices 107=0 ∧ (run setupAssignments s).indices 0=s.indices 0 :=by
  simp [setupAssignments,run,applyAssignment,destination,value,targetQ]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 108 ≤ i) :
    (run setupAssignments s).indices i=s.indices i :=by
  have hd : ∀a ∈ setupAssignments, destination a ≤ 107 :=by simp [setupAssignments,destination]
  apply run_index_outside
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem save_value (s : MachineState) :
    (run saveAssignments s).indices 18=s.indices 100+s.indices 107 :=by
  simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_other (s : MachineState) (i : ℕ) (hi : i ≠ 18) :
    (run saveAssignments s).indices i=s.indices i :=by
  simp [saveAssignments,run,applyAssignment,destination,value,Function.update_apply,hi]

end NLARootSeedPrecisionMachine
end
