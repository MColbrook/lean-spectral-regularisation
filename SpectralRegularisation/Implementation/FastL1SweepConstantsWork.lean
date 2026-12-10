module

public import SpectralRegularisation.Implementation.FastL1SweepAuditWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixConstantWork

@[expose] public section

/-! Fixed-value invariants for the charged setup constants. A literal
may rewrite the same zero/one/two/three value; every other instruction
keeps it. Generic Nat invariance is reused from the checked prefix code.
REAL zero is proved from ordinary instruction semantics, never assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepConstants
open DeterministicSpectralRegularisation NLARealRegisterFrames NLAFastL1SweepProgram
  NLAFastL1TreePrefixConstant

@[reducible]
def safeZeroInstruction (r : ℕ) (instruction : Instruction) : Prop:=
  match instruction with
  | .literal d q _=>d≠r ∨ q=0
  | _=>registerDestination instruction≠some r

instance safeZeroDecidable (r : ℕ) (instruction : Instruction) : Decidable (safeZeroInstruction r instruction) := by
  cases instruction <;> exact inferInstance

def preservesZero (p : Program) (r : ℕ) : Prop:=
  p.all (fun instruction=>decide (safeZeroInstruction r instruction))=true

theorem step_zero (p : Program) (r : ℕ) (s final : MachineState)
    (hSafe : preservesZero p r) (hZero : s.registers r=0) (he : step p s=some final) : final.registers r=0 := by
  cases hFetch : p[s.pc]? with
  | none=>simp [step,hFetch] at he
  | some instruction=>
    have hInstruction : safeZeroInstruction r instruction:=
      of_decide_eq_true ((List.all_eq_true.mp hSafe) instruction (List.mem_of_getElem? hFetch))
    cases instruction <;> simp [step,hFetch] at he
    all_goals try split_ifs at he
    all_goals try rcases he with ⟨hNonzero,he⟩
    all_goals try subst final
    all_goals simp_all [safeZeroInstruction,registerDestination,Function.update_apply]
    all_goals try omega
    intro hEqual
    rcases hInstruction with hDifferent|hRational
    · exact False.elim (hDifferent hEqual.symm)
    · exact hRational

theorem execute_zero (p : Program) (r ticks : ℕ) (s final : MachineState)
    (hSafe : preservesZero p r) (hZero : s.registers r=0) (he : execute p ticks s=some final) :
    final.registers r=0 := by
  induction ticks generalizing s with
  | zero=>
    have hEq : s=final:=Option.some.inj he
    simpa only [←hEq] using hZero
  | succ ticks ih=>
    cases hStep : step p s with
    | none=>simp [execute,hStep] at he
    | some mid=>
      have hRest : execute p ticks mid=some final:=by simpa only [execute,hStep,Option.bind_some] using he
      exact ih mid (step_zero p r s mid hSafe hZero hStep) hRest

theorem fixed_zero : preservesValue sweepProgram 114710 0:=by
  unfold preservesValue
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

theorem fixed_one : preservesValue sweepProgram 114711 1:=by
  unfold preservesValue
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

theorem fixed_two : preservesValue sweepProgram 114712 2:=by
  unfold preservesValue
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

theorem fixed_three : preservesValue sweepProgram 114713 3:=by
  unfold preservesValue
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

theorem fixed_real_zero : preservesZero sweepProgram 23:=by
  unfold preservesZero
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

end NLAFastL1SweepConstants
end
