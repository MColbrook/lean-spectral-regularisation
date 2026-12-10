module

public import SpectralRegularisation.Implementation.RootNaturalRegisterFrameWork
public import SpectralRegularisation.Implementation.RootNaturalRegisterExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootNaturalRegisterCompiler
open DeterministicSpectralRegularisation

theorem naturalWrites_rename (σ : Equiv.Perm ℕ) (p : Program) :
    naturalWrites (renameProgram σ p)=(naturalWrites p).map σ := by
  induction p with
  | nil => rfl
  | cons instruction tail ih =>
    simp only [naturalWrites,renameProgram,List.map_cons,List.filterMap_cons] at ih ⊢
    rw [writtenIndex_rename]
    cases hw : writtenIndex instruction <;> simp_all

theorem renamed_index_frame (σ : Equiv.Perm ℕ) (p : Program) (bound : ℕ)
    (hBound : ∀d∈naturalWrites p,σ d < bound)
    (ticks : ℕ) (s t : MachineState)
    (he : execute (renameProgram σ p) ticks s=some t) (i : ℕ) (hi : bound ≤ i) :
    t.indices i=s.indices i := by
  apply execute_index_frame (renameProgram σ p) ticks s t i ?_ he
  intro hm
  rw [naturalWrites_rename] at hm
  obtain ⟨d,hd,hdi⟩:=List.mem_map.mp hm
  have hlt:=hBound d hd
  omega

theorem renameState_fixed_index (σ : Equiv.Perm ℕ) (s : MachineState) (i : ℕ)
    (hfix : σ i=i) : (renameState σ s).indices i=s.indices i := by
  change s.indices (σ.symm i)=s.indices i
  apply congrArg s.indices
  calc
    σ.symm i=σ.symm (σ i) := congrArg σ.symm hfix.symm
    _=i := σ.symm_apply_apply i

/-- The transformation preserves exact steps, halting and all real/memory
results. The independent write-set bound supplies the desired high-index frame.
Choosing an actual finite permutation and proving its bound for a particular
compiled product program remain separate obligations. -/
theorem renamed_run (σ : Equiv.Perm ℕ) (p : Program) (bound : ℕ)
    (hBound : ∀d∈naturalWrites p,σ d < bound)
    (ticks : ℕ) (initial final : MachineState)
    (he : execute p ticks initial=some final) (hh : Halted p final) :
    ∃f,execute (renameProgram σ p) ticks (renameState σ initial)=some f ∧
      Halted (renameProgram σ p) f ∧ f.memory=final.memory ∧
      f.registers=final.registers ∧
      (∀i,bound ≤ i → f.indices i=(renameState σ initial).indices i) := by
  have he':=execute_renamed_some σ p ticks initial final he
  refine ⟨renameState σ final,he',rename_halted σ p final hh,rfl,rfl,?_⟩
  intro i hi
  exact renamed_index_frame σ p bound hBound ticks _ _ he' i hi

end NLARootNaturalRegisterCompiler
end
