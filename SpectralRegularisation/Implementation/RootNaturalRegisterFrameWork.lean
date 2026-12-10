module

public import SpectralRegularisation.Implementation.RootNaturalRegisterCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootNaturalRegisterCompiler
open DeterministicSpectralRegularisation

theorem naturalWrites_of_fetch (p : Program) (pc : ℕ) (instruction : Instruction)
    (d : ℕ) (hf : p[pc]?=some instruction) (hw : writtenIndex instruction=some d) :
    d∈naturalWrites p := by
  have hm : instruction∈p := List.mem_of_getElem? hf
  exact List.mem_filterMap.mpr ⟨instruction,hm,hw⟩

theorem step_index_frame (p : Program) (s t : MachineState) (i : ℕ)
    (hi : i∉naturalWrites p) (he : step p s=some t) :
    t.indices i=s.indices i := by
  classical
  cases hf : p[s.pc]? with
  | none => simp [step,hf] at he
  | some instruction =>
    have hw : writtenIndex instruction≠some i := by
      intro h
      exact hi (naturalWrites_of_fetch p s.pc instruction i hf h)
    cases instruction <;> simp [step,hf] at he
    all_goals try split_ifs at he
    all_goals try simp_all only [Option.some.injEq,reduceCtorEq]
    all_goals try rcases he with ⟨_,he⟩
    all_goals try subst t
    all_goals simp_all [writtenIndex,Function.update_apply,ne_comm]

theorem execute_index_frame (p : Program) (ticks : ℕ) (s t : MachineState) (i : ℕ)
    (hi : i∉naturalWrites p) (he : execute p ticks s=some t) :
    t.indices i=s.indices i := by
  induction ticks generalizing s t with
  | zero =>
    simp only [execute,Option.some.injEq] at he
    subst t
    rfl
  | succ ticks ih =>
    simp only [execute] at he
    cases hs : step p s with
    | none => simp [hs] at he
    | some u =>
      rw [hs,Option.bind_some] at he
      exact (ih u t he).trans (step_index_frame p s u i hi hs)

end NLARootNaturalRegisterCompiler
end
