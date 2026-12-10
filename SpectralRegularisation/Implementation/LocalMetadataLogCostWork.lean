module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace NLAUniformMatrixSchedulerTerms

theorem clog_two_succ_le (x : ℕ) : Nat.clog 2 (x + 1) ≤ x := by
  apply Nat.clog_le_of_le_pow
  induction x with
  | zero => norm_num
  | succ x ih =>
    rw [pow_succ]
    omega

end NLAUniformMatrixSchedulerTerms
