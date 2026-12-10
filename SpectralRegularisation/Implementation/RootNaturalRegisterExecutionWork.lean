module

public import SpectralRegularisation.Implementation.RootNaturalRegisterCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootNaturalRegisterCompiler
open DeterministicSpectralRegularisation

theorem rename_step (σ : Equiv.Perm ℕ) (p : Program) (s : MachineState) :
    step (renameProgram σ p) (renameState σ s)=(step p s).map (renameState σ) := by
  classical
  cases hf : p[s.pc]? with
  | none => simp [step,renameProgram,renameState,hf]
  | some instruction =>
    cases instruction <;>
      simp [step,renameProgram,renameInstruction,renameState,hf,update_comp_symm]
    all_goals first | rfl | (split_ifs <;> simp_all [renameState])

theorem rename_execute (σ : Equiv.Perm ℕ) (p : Program) (ticks : ℕ) (s : MachineState) :
    execute (renameProgram σ p) ticks (renameState σ s)=
      (execute p ticks s).map (renameState σ) := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks ih =>
    simp only [execute,rename_step]
    cases hs : step p s with
    | none => simp [hs]
    | some u =>
      simpa only [hs,Option.map_some,Option.bind_some] using ih u

theorem rename_halted (σ : Equiv.Perm ℕ) (p : Program) (s : MachineState)
    (h : Halted p s) : Halted (renameProgram σ p) (renameState σ s) := by
  have hf : p[s.pc]?=some .halt := h
  simp [Halted,renameProgram,renameState,hf,renameInstruction]

theorem execute_renamed_some (σ : Equiv.Perm ℕ) (p : Program) (ticks : ℕ)
    (s t : MachineState) (h : execute p ticks s=some t) :
    execute (renameProgram σ p) ticks (renameState σ s)=some (renameState σ t) := by
  rw [rename_execute,h]
  rfl

theorem renameState_unrename (σ : Equiv.Perm ℕ) (s : MachineState) :
    renameState σ (renameState σ.symm s)=s := by
  simpa only [Equiv.symm_symm] using renameState_inverse σ.symm s

theorem execute_from_renamed_initial (σ : Equiv.Perm ℕ) (p : Program)
    (ticks : ℕ) (s : MachineState) :
    execute (renameProgram σ p) ticks s=
      (execute p ticks (renameState σ.symm s)).map (renameState σ) := by
  have h:=rename_execute σ p ticks (renameState σ.symm s)
  rw [renameState_unrename] at h
  exact h

end NLARootNaturalRegisterCompiler
end
