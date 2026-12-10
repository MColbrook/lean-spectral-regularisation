module

public import SpectralRegularisation.Implementation.RootTheoremOneOneCompleteWork

@[expose] public section
noncomputable section
namespace NLAPaperOperationCount
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

/-- Each address is already a natural word. Its field view is its exact
nonnegative integer, with the same order and the same arithmetic. -/
theorem natural_field_representation (a b:ℕ) :
    (((a+b:ℕ):ℝ)=(a:ℝ)+b) ∧ (((a*b:ℕ):ℝ)=(a:ℝ)*b) ∧
    ((a:ℝ)<b ↔ a<b) ∧ ((a:ℝ)=b ↔ a=b) ∧
    (((a-b:ℕ):ℝ)=if (a:ℝ)<b then 0 else (a:ℝ)-b) := by
  refine ⟨Nat.cast_add _ _,Nat.cast_mul _ _,Nat.cast_lt,Nat.cast_inj,?_⟩
  split_ifs with h
  · have le:a≤b:=(Nat.cast_lt.mp h).le
    simp [Nat.sub_eq_zero_of_le le]
  · have le:b≤a:=by exact_mod_cast le_of_not_gt h
    exact Nat.cast_sub le

/-- Upper allowance on scalar operations/comparisons at this instruction.
Division includes its zero check; truncated subtraction includes its comparison.
Counting copies, literal loads and random-access transfers as one is conservative
for the arithmetic-only convention. -/
def scalarAllowance : Instruction→ℕ
  | .div .. | .indexSub .. => 2
  | .halt => 0
  | _ => 1

theorem scalar_allowance_le_two (i:Instruction) : scalarAllowance i≤2 :=by
  cases i <;> simp [scalarAllowance]

/-- Instrument the original RAM transition, retaining the actual final state.
The operational instruction fetch determines the charge at each visited PC. -/
def counted (p:Program) : ℕ→MachineState→Option (MachineState×ℕ)
  | 0,s => some (s,0)
  | t+1,s => do
    let i←p[s.pc]?
    let a←step p s
    let (f,c)←counted p t a
    return (f,scalarAllowance i+c)

theorem semantic_count {p:Program}{t:ℕ}{s f:MachineState}
    (ok:execute p t s=some f) : ∃ c,counted p t s=some (f,c) ∧ c≤2*t:=by
  induction t generalizing s with
  | zero =>
    have eq:s=f:=by simpa only [execute,Option.some.injEq] using ok
    subst f
    exact ⟨0,rfl,by omega⟩
  | succ t ih =>
    cases fetch:p[s.pc]? with
    | none =>
      have bad:step p s=none:=by simp [step,fetch]
      simp [execute,bad] at ok
    | some i =>
      cases advance:step p s with
      | none => simp [execute,advance] at ok
      | some a =>
        have rest:execute p t a=some f:=by simpa [execute,advance] using ok
        obtain ⟨c,run,bound⟩:=ih rest
        exact ⟨scalarAllowance i+c,by simp [counted,fetch,advance,run],by have:=scalar_allowance_le_two i;omega⟩

theorem no_zero_divisor {p:Program}{s f:MachineState}{d a b j:ℕ}
    (fetch:p[s.pc]?=some (.div d a b j))(ok:step p s=some f):s.registers b≠0:=by
  intro zero
  simp [step,fetch,zero] at ok

/-- The arithmetic/comparison upper allowance is bounded on the same successful
run and decoded outputs supplied by the complete native Theorem 1.1. -/
theorem theorem_one_one_with_scalar_accounting :
    ∃ (code:Program) (C K:ℝ) (d:ℕ),0<C ∧ 0<K ∧
      ∀(n:ℕ),2≤n → ∀ A:CMatrix n,‖A‖≤1 → ∀δ:ℝ,0<δ → δ<1/2 →
        ∃ (ticks operations:ℕ) (s:MachineState),
          execute code ticks (initialState n A δ)=some s ∧ Halted code s ∧
          counted code ticks (initialState n A δ)=some (s,operations) ∧
          CorrectOutput A δ C (decodeOutput n s.memory) ∧ operations≤2*ticks ∧
          (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^d ∧
          (operations:ℝ)≤(2*K)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^d:=by
  obtain ⟨code,C,K,d,hC,hK,allCases⟩:=NLARootBatch.MixedReference.complete_theorem_one_one
  refine ⟨code,C,K,d,hC,hK,?_⟩
  intro n hn A norm δ pos small
  obtain ⟨t,s,ex,halt,out,work⟩:=allCases n hn A norm δ pos small
  obtain ⟨c,paid,twice⟩:=semantic_count ex
  have bound:(c:ℝ)≤2*(t:ℝ):=by exact_mod_cast twice
  exact ⟨t,c,s,ex,halt,paid,out,twice,work,by linarith only [bound,work]⟩
end NLAPaperOperationCount
end
