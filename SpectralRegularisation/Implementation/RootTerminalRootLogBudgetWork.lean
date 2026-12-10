module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section
namespace NLARootTerminalClock

theorem poly_by_exp (k : ℕ) : (k+1)^12≤33^12*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases small : k+2≤33
    · exact (Nat.pow_le_pow_left small 12).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have step : 32*(k+2)≤33*(k+1):=by omega
      have ratio : (k+2)^12≤2*(k+1)^12:=by
        have h:=Nat.pow_le_pow_left step 12
        simp only [Nat.mul_pow] at h
        have c : (33:ℕ)^12≤32^12*2:=by norm_num
        have b:=h.trans (Nat.mul_le_mul_right ((k+1)^12) c)
        rw [Nat.mul_assoc] at b
        exact Nat.le_of_mul_le_mul_left b (by positivity)
      calc
        (k+1+1)^12 ≤ 2*(k+1)^12 := ratio
        _ ≤ 2*(33^12*2^k) := Nat.mul_le_mul_left 2 ih
        _ = 33^12*2^(k+1) := by rw [pow_succ];ring

theorem clog12_linear (n : ℕ) : (Nat.clog 2 n+1)^12≤(2*33^12)*max 1 n := by
  have cap : 2^Nat.clog 2 n≤2*max 1 n := by
    cases h : Nat.clog 2 n with
    | zero => simp;omega
    | succ k =>
      have lt : 2^k<n:=Nat.pow_lt_of_lt_clog (by omega)
      rw [pow_succ]
      omega
  calc
    _ ≤ 33^12*2^Nat.clog 2 n := poly_by_exp _
    _ ≤ 33^12*(2*max 1 n) := Nat.mul_le_mul_left _ cap
    _ = _ := by ring
#print axioms poly_by_exp
#print axioms clog12_linear
end NLARootTerminalClock

