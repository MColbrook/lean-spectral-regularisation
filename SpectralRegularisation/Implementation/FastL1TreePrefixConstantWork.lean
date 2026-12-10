module

public import SpectralRegularisation.Implementation.FastL1TreePrefixAuditWork

@[expose] public section

/-! Constant-value index invariants for the actual whole query program.
Unlike a write frame, this permits its charged setup literals to write
the same fixed value. The generic proof follows Solution.step_keeps_index. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixConstant
open DeterministicSpectralRegularisation NLAFastL1TreePrefixProgram

@[reducible]
def safeInstruction (i v : ℕ) (instruction : Instruction) : Prop :=
  match instruction with
  | .indexLiteral d w _ => d≠i ∨ w=v
  | _ => instruction.indexDestination≠some i

instance safeDecidable (i v : ℕ) (instruction : Instruction) : Decidable (safeInstruction i v instruction) := by
  cases instruction <;> exact inferInstance

def preservesValue (p : Program) (i v : ℕ) : Prop:=
  p.all (fun instruction=>decide (safeInstruction i v instruction))=true

theorem step_value (p : Program) (i v : ℕ) (s final : MachineState)
    (hSafe : preservesValue p i v) (hValue : s.indices i=v) (he : step p s=some final) :
    final.indices i=v := by
  cases hFetch : p[s.pc]? with
  | none => simp [step,hFetch] at he
  | some instruction =>
    have hInstruction : safeInstruction i v instruction:=
      of_decide_eq_true ((List.all_eq_true.mp hSafe) instruction (List.mem_of_getElem? hFetch))
    cases instruction <;> simp [step,hFetch] at he
    all_goals try split_ifs at he
    all_goals try rcases he with ⟨hNonzero,he⟩
    all_goals try subst final
    all_goals simp_all [safeInstruction,Instruction.indexDestination,Function.update_apply]
    all_goals try omega

theorem execute_value (p : Program) (i v ticks : ℕ) (s final : MachineState)
    (hSafe : preservesValue p i v) (hValue : s.indices i=v)
    (he : execute p ticks s=some final) : final.indices i=v := by
  induction ticks generalizing s with
  | zero =>
    have hEq : s=final:=Option.some.inj he
    simpa only [←hEq] using hValue
  | succ ticks ih =>
    cases hStep : step p s with
    | none => simp [execute,hStep] at he
    | some mid =>
      have hRest : execute p ticks mid=some final:=by simpa only [execute,hStep,Option.bind_some] using he
      exact ih mid (step_value p i v s mid hSafe hValue hStep) hRest

theorem fixed_zero : preservesValue prefixProgram 114610 0:=by unfold preservesValue;decide
theorem fixed_one : preservesValue prefixProgram 114611 1:=by unfold preservesValue;decide
theorem fixed_two : preservesValue prefixProgram 114612 2:=by unfold preservesValue;decide
theorem fixed_nine : preservesValue prefixProgram 114613 9:=by unfold preservesValue;decide

end NLAFastL1TreePrefixConstant
end
