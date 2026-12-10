module

public import SpectralRegularisation.Implementation.RootRecursionSizeWork

@[expose] public section

/-! Proof-only precision envelopes along the actual degree-decreasing calls.
The request multiplier is polynomial in the original degree. Its logarithm
grows linearly in the proven logarithmic path depth; precision itself is not
mistakenly assumed to stay polynomial. Nothing here is a RAM input/opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionPrecisionEnvelope
open NLARootRecursionSize NLARootPrecisionProgram NLARootSplitNumerics

def requestCap (n rootBits level : ℕ) : ℕ :=
  (precisionMultiplier n)^level*(rootBits+n+2)

theorem multiplier_pos (n : ℕ) : 0<precisionMultiplier n := by
  dsimp [precisionMultiplier];positivity

theorem factor_floor_eq (m d b : ℕ) (hd : d≤m) :
    max (precisionB m b) (d+1)=precisionB m b := by
  apply max_eq_left
  dsimp [precisionB];omega

theorem derivative_floor_eq (m d b : ℕ) (hd : 0<d) (hdm : d≤m) :
    max (childExponent m d (dilation m) b) (d+1)=childExponent m d (dilation m) b := by
  apply max_eq_left
  have hB : d+1≤precisionB m b := by dsimp [precisionB];omega
  have hArg : precisionB m b ≤ precisionB m b+Nat.clog 2 (ceilInput d (dilation m))+1 := by omega
  have hD : precisionB m b+Nat.clog 2 (ceilInput d (dilation m))+1 ≤
      d*(precisionB m b+Nat.clog 2 (ceilInput d (dilation m))+1) := by
    nlinarith
  exact hB.trans (hArg.trans hD)

theorem initial_cap (n b : ℕ) :
    max b (n+1)+1 ≤ requestCap n b 0 := by
  dsimp [requestCap]
  simp only [pow_zero,one_mul]
  have hMax : max b (n+1) ≤ b+n+1 := max_le (by omega) (by omega)
  omega

theorem step_cap (n rootBits level b childBits : ℕ)
    (hB : b+1≤requestCap n rootBits level)
    (hStep : childBits+1≤precisionMultiplier n*(b+1)) :
    childBits+1≤requestCap n rootBits (level+1) := by
  have h:=hStep.trans (Nat.mul_le_mul_left (precisionMultiplier n) hB)
  simpa [requestCap,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem clog_product (a b : ℕ) :
    Nat.clog 2 (a*b) ≤ Nat.clog 2 a+Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  calc
    a*b ≤ 2^(Nat.clog 2 a)*2^(Nat.clog 2 b) :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)
    _ = _ := by rw [pow_add]

theorem clog_power (a level : ℕ) :
    Nat.clog 2 (a^level) ≤ level*Nat.clog 2 a := by
  apply Nat.clog_le_of_le_pow
  calc
    a^level ≤ (2^(Nat.clog 2 a))^level := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) level
    _ = _ := by rw [←pow_mul];congr 1;ring

theorem multiplier_clog (n : ℕ) :
    Nat.clog 2 (precisionMultiplier n) ≤ 10+2*Nat.clog 2 (n+1) := by
  have h:=clog_product 1000 ((n+1)^2)
  have h1000 : Nat.clog 2 1000≤10 := Nat.clog_le_of_le_pow (by norm_num)
  have hPower:=clog_power (n+1) 2
  dsimp [precisionMultiplier]
  omega

theorem request_log_bound (n rootBits level bits : ℕ)
    (hDepth : level≤depthRank n+1) (hBits : bits+1≤requestCap n rootBits level) :
    Nat.clog 2 (bits+1) ≤
      (50*Nat.clog 2 n+201)*(10+2*Nat.clog 2 (n+1))+Nat.clog 2 (rootBits+n+2) := by
  have h1:=Nat.clog_mono_right 2 hBits
  have h2:=clog_product ((precisionMultiplier n)^level) (rootBits+n+2)
  have h3:=clog_power (precisionMultiplier n) level
  have h4:=multiplier_clog n
  have hLevel : level≤50*Nat.clog 2 n+201 := by have h:=rank_le_log n;omega
  have hProd:=Nat.mul_le_mul hLevel h4
  dsimp [requestCap] at h1
  omega

end NLARootRecursionPrecisionEnvelope
end
