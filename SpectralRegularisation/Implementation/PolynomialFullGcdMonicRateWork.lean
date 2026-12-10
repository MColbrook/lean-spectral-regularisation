module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterRateWork

@[expose] public section

/-! The actual linear fresh-copy/normalization frontend fits the same uniform
positive-epsilon bound. This is numerical bookkeeping, not a trace premise. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicRate
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialFullGcdOuterRate

theorem monicClockConstant_positive (power : ℕ) : 0 < monicClockConstant power := by
  have h:=clockConstant_positive power
  unfold monicClockConstant
  linarith

theorem frontend_absorbed (power size count : ℕ) (hs : 0 < size) (hc : count ≤ size) :
    clockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^3*((2*size:ℕ):ℝ)^exponent power+
      ((30*count+93*(2*size)+240:ℕ):ℝ) ≤
    monicClockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^3*((2*size:ℕ):ℝ)^exponent power := by
  let L:ℝ:=(Nat.clog 2 (2*size+1):ℝ)+1
  let V:ℝ:=((2*size:ℕ):ℝ)^exponent power
  have hp : 1 ≤ exponent power := by
    unfold exponent
    have h : (0:ℝ) ≤ (power:ℝ)⁻¹ := by positivity
    linarith only [h]
  have hl : 1 ≤ L := by
    dsimp [L]
    have h : 0 ≤ (Nat.clog 2 (2*size+1):ℝ) := by positivity
    linarith only [h]
  have hb : (1:ℝ) ≤ ((2*size:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*size)
  have hv : ((2*size:ℕ):ℝ) ≤ V := by
    dsimp [V]
    calc
      ((2*size:ℕ):ℝ)=((2*size:ℕ):ℝ)^(1:ℝ) := by simp
      _≤((2*size:ℕ):ℝ)^exponent power := by gcongr
  have hl3 : 1 ≤ L^3 := by
    calc
      (1:ℝ)=(1:ℝ)^3 := by ring
      _≤L^3 := by gcongr
  have hVnonnegative : 0 ≤ V := by dsimp [V];positivity
  have hprod : (size:ℝ) ≤ L^3*V := by
    calc
      (size:ℝ) ≤ ((2*size:ℕ):ℝ) := by exact_mod_cast (by omega : size ≤ 2*size)
      _≤V := hv
      _=1*V := by ring
      _≤L^3*V := mul_le_mul_of_nonneg_right hl3 hVnonnegative
  have hSize : (1:ℝ) ≤ (size:ℝ) := by exact_mod_cast hs
  have hCount : (count:ℝ) ≤ (size:ℝ) := by exact_mod_cast hc
  change clockConstant power*L^3*V+((30*count+93*(2*size)+240:ℕ):ℝ) ≤
    (clockConstant power+1000)*L^3*V
  push_cast
  nlinarith only [hSize,hCount,hprod]

end NLAPolynomialFullGcdMonicRate
end
