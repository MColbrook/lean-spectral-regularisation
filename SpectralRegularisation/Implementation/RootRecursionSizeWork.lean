module

public import SpectralRegularisation.Implementation.RootPrecisionDomainWork
public import SpectralRegularisation.Implementation.RootSplitNumericsWork

@[expose] public section

/-! Exact ghost depth and precision bounds for the implemented root calls.
The fiftieth-power comparison is checked by kernel rational/integer arithmetic.
No rank, logarithm, power or precision envelope is a runtime input/opcode.
Large children shrink by49/50; the at-most200 small tail decreases degree. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionSize
open NLARootPrecisionProgram NLARootPrecisionDomain NLARootSplitNumerics

def depthRank (m : ℕ) : ℕ := Nat.clog 2 (m^50)+min m 200

def precisionMultiplier (n : ℕ) : ℕ := 1000*(n+1)^2

theorem fifty_power_margin : 2*(49:ℕ)^50 < (50:ℕ)^50 := by norm_num

theorem contraction_power (m d : ℕ) (h : 50*d ≤ 49*m) :
    2*d^50 ≤ m^50 := by
  have hp : (50*d)^50 ≤ (49*m)^50 := Nat.pow_le_pow_left h 50
  rw [mul_pow,mul_pow] at hp
  have hq : (2:ℕ)*49^50 ≤ 50^50 := fifty_power_margin.le
  have hmul:=Nat.mul_le_mul_right (m^50) hq
  have h2:=Nat.mul_le_mul_left 2 hp
  have hScaled : 50^50*(2*d^50) ≤ 50^50*m^50 := by nlinarith only [h2,hmul]
  exact Nat.le_of_mul_le_mul_left hScaled (by positivity)

theorem clog_strict_of_double (x y : ℕ) (hx : 0<x) (h : 2*x ≤ y) :
    Nat.clog 2 x < Nat.clog 2 y := by
  have hy : 1<y := by omega
  have hL : 0<Nat.clog 2 y := Nat.clog_pos (by decide) hy
  have hp : y ≤ 2^(Nat.clog 2 y) := Nat.le_pow_clog (by decide) y
  have hEq : 2^(Nat.clog 2 y)=2*2^(Nat.clog 2 y-1) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ Nat.clog 2 y)]
  rw [hEq] at hp
  have hxPow : x ≤ 2^(Nat.clog 2 y-1) := by omega
  have hBound : Nat.clog 2 x ≤ Nat.clog 2 y-1 := Nat.clog_le_of_le_pow hxPow
  omega

theorem rank_le_log (m : ℕ) : depthRank m ≤ 50*Nat.clog 2 m+200 := by
  have hp : m^50 ≤ 2^(50*Nat.clog 2 m) := by
    calc
      _ ≤ (2^(Nat.clog 2 m))^50 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) 50
      _ = _ := by rw [←pow_mul];congr 1;omega
  have hc : Nat.clog 2 (m^50) ≤ 50*Nat.clog 2 m := Nat.clog_le_of_le_pow hp
  dsimp [depthRank]
  omega

theorem rank_decreases (m d : ℕ) (hd : d<m)
    (hLarge : 200<m → 50*d ≤ 49*m) :
    depthRank d < depthRank m := by
  by_cases hm : m≤200
  · have hc : Nat.clog 2 (d^50) ≤ Nat.clog 2 (m^50) :=
      Nat.clog_mono_right 2 (Nat.pow_le_pow_left hd.le 50)
    simp only [depthRank,min_eq_left (by omega : d≤200),min_eq_left hm]
    omega
  · have hm' : 200<m := by omega
    by_cases hz : d=0
    · subst d
      have hMin : min m 200=200 := min_eq_right (by omega)
      simp [depthRank,hMin]
    · have hc : Nat.clog 2 (d^50) < Nat.clog 2 (m^50) :=
        clog_strict_of_double (d^50) (m^50) (by positivity) (contraction_power m d (hLarge hm'))
      have hMin : min d 200 ≤ min m 200 := min_le_min hd.le le_rfl
      dsimp [depthRank];omega

theorem effective_request_bound (n m b : ℕ) (hm : m≤n) :
    max b (m+1)+1 ≤ (n+2)*(b+1) := by
  have hx : max b (m+1) ≤ b+n+1 := max_le (by omega) (by omega)
  nlinarith

theorem factor_precision_linear (n m b : ℕ) (hm : m≤n) :
    precisionB m b+1 ≤ precisionMultiplier n*(b+1) := by
  have hCap : 20*m+21 ≤ precisionMultiplier n := by
    dsimp [precisionMultiplier]
    nlinarith [Nat.zero_le (n*n)]
  have hStep : precisionB m b+1 ≤ (20*m+21)*(b+1) := by
    dsimp [precisionB]
    nlinarith [Nat.zero_le (m*b)]
  exact hStep.trans (Nat.mul_le_mul_right (b+1) hCap)

theorem pow_two_dominates (n : ℕ) : n ≤ (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0<(2:ℕ)^n := pow_pos (by decide) n
    rw [pow_succ]
    omega

theorem derivative_precision_linear (n m d b : ℕ) (hm : m≤n) (hd : d≤m) :
    childExponent m d (m+3) b+1 ≤ precisionMultiplier n*(b+1) := by
  have h:=childExponent_bound m d (m+3) b
  have hD : Nat.clog 2 d ≤ d := by
    apply Nat.clog_le_of_le_pow
    exact pow_two_dominates d
  have hS : Nat.clog 2 (m+3) ≤ m+3 := by
    apply Nat.clog_le_of_le_pow
    exact pow_two_dominates (m+3)
  have hArg : precisionB m b+13+Nat.clog 2 d+Nat.clog 2 (m+3) ≤ b+22*n+36 := by
    dsimp [precisionB];omega
  have hMain : childExponent m d (m+3) b ≤ n*(b+22*n+36) :=
    h.trans (Nat.mul_le_mul (hd.trans hm) hArg)
  dsimp [precisionMultiplier]
  nlinarith [Nat.zero_le b,Nat.zero_le n,Nat.zero_le (n*n*b)]

end NLARootRecursionSize
end
