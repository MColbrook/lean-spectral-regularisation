module

public import SpectralRegularisation

@[expose] public section

/-! Explicit coefficient-recovery precision, manuscript607--616.  Here b is
a COEFFICIENT error request; it is not a requested root-matching error.  The
six Nat functions are ghost specifications of charged index arithmetic and
ceil-log kernels, whose execution is a separate client. No N-length array.
Bernoulli is Mathlib's one_add_mul_le_pow, with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedCircleRecoveryPrecision

def recoveryBits (b m : ℕ) : ℕ := b+40*m+40+Nat.clog 2 (m+1)
def decayBlock (m : ℕ) : ℕ := 2^23*m
def decayRounds (b m : ℕ) : ℕ := recoveryBits b m+Nat.clog 2 (2*m)+1
def powerThreshold (b m : ℕ) : ℕ := m+decayBlock m*decayRounds b m
def powerDepth (b m : ℕ) : ℕ := Nat.clog 2 (powerThreshold b m)
def powerExponent (b m : ℕ) : ℕ := 2^(powerDepth b m)

theorem threshold_ge_two_mul (b m : ℕ) : 2*m≤powerThreshold b m := by
  have ht : 1≤decayRounds b m := by simp only [decayRounds];omega
  have hL : m≤decayBlock m := by simp only [decayBlock];omega
  unfold powerThreshold
  nlinarith

theorem exponent_ge_threshold (b m : ℕ) : powerThreshold b m≤powerExponent b m := by
  exact Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _

theorem exponent_tail_length (b m : ℕ) :
    decayBlock m*decayRounds b m≤powerExponent b m-m := by
  have h:=exponent_ge_threshold b m
  unfold powerThreshold at h
  omega

theorem block_growth (m : ℕ) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1≤(2:ℝ)^22*(m:ℝ)*sigma) :
    3≤(1+sigma)^(decayBlock m) := by
  have hBernoulli:=one_add_mul_le_pow (by linarith : -2 ≤ sigma) (decayBlock m)
  have hBlock : 2≤(decayBlock m:ℝ)*sigma := by
    norm_num [decayBlock,Nat.cast_mul] at *
    nlinarith
  linarith

theorem block_decay (m : ℕ) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1≤(2:ℝ)^22*(m:ℝ)*sigma) :
    ((1+sigma)⁻¹)^(decayBlock m)≤(1:ℝ)/2 := by
  have hGrow:=block_growth m sigma hsigma hGap
  have hPos : 0<(1+sigma)^(decayBlock m) := pow_pos (by linarith) _
  rw [inv_pow,inv_eq_one_div]
  apply (div_le_iff₀ hPos).2
  linarith

theorem dyadic_tail_accuracy (b m : ℕ) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1≤(2:ℝ)^22*(m:ℝ)*sigma) :
    2*(m:ℝ)*((1+sigma)⁻¹)^(powerExponent b m-m)≤
      ((1:ℝ)/2)^(recoveryBits b m) := by
  let q : ℝ := (1+sigma)⁻¹
  let c : ℕ := Nat.clog 2 (2*m)
  let d : ℕ := recoveryBits b m
  have hq0 : 0≤q := by dsimp [q];positivity
  have hq1 : q≤1 := by
    dsimp [q]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0<1+sigma)).2
    linarith
  have hBlock : q^(decayBlock m)≤(1:ℝ)/2 := block_decay m sigma hsigma hGap
  have hTail : q^(powerExponent b m-m)≤((1:ℝ)/2)^(d+c+1) := by
    calc
      q^(powerExponent b m-m)≤q^(decayBlock m*decayRounds b m) :=
        pow_le_pow_of_le_one hq0 hq1 (exponent_tail_length b m)
      _=(q^(decayBlock m))^(decayRounds b m) := pow_mul _ _ _
      _≤((1:ℝ)/2)^(decayRounds b m) :=
        pow_le_pow_left₀ (pow_nonneg hq0 _) hBlock _
      _=((1:ℝ)/2)^(d+c+1) := rfl
  have hCount : (2*(m:ℝ))≤(2:ℝ)^c := by
    have h:=Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (2*m)
    exact_mod_cast h
  have hScale : 2*(m:ℝ)*((1:ℝ)/2)^c≤1 := by
    calc
      2*(m:ℝ)*((1:ℝ)/2)^c≤(2:ℝ)^c*((1:ℝ)/2)^c :=
        mul_le_mul_of_nonneg_right hCount (by positivity)
      _=((2:ℝ)*((1:ℝ)/2))^c := (mul_pow _ _ _).symm
      _=1 := by norm_num
  calc
    2*(m:ℝ)*q^(powerExponent b m-m)≤2*(m:ℝ)*((1:ℝ)/2)^(d+c+1) :=
      mul_le_mul_of_nonneg_left hTail (by positivity)
    _=((1:ℝ)/2)^d*(2*(m:ℝ)*((1:ℝ)/2)^c)*((1:ℝ)/2) := by
      rw [pow_add,pow_add,pow_one]
      ring
    _≤((1:ℝ)/2)^d*1*((1:ℝ)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity)) (by positivity)
    _≤((1:ℝ)/2)^d := by
      have hNonnegative : 0≤((1:ℝ)/2)^d := by positivity
      nlinarith

theorem dyadic_error_notation (b m : ℕ) :
    ((1:ℝ)/2)^(recoveryBits b m)=((2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)))⁻¹ := by
  simp only [recoveryBits,one_div,inv_pow]

end NLABalancedCircleRecoveryPrecision
end
