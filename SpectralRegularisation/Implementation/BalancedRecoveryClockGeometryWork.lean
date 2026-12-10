module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryErrorBudgetWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

/-! Input-independent logarithmic size geometry for the EXACT computed depth.
These arithmetic helpers do not assume or supply an execution/cost witness. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClockGeometry

def inputSize (m b : ℕ) : ℕ := m+b+2
def logSize (m b : ℕ) : ℕ := Nat.clog 2 (inputSize m b)+1
def mass (m : ℕ) : ℝ := (m:ℝ)^(3/2:ℝ)

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (NLABalancedRecoveryErrorBudget.nat_le_two_pow n)

theorem recovery_argument_bound (m b : ℕ) :
    m+8388608*m*(b+40*m+40+Nat.clog 2 (m+1)+Nat.clog 2 (2*m)+1) ≤
      2^40*(inputSize m b)^2 := by
  have h1:=clog_le_self (m+1)
  have h2:=clog_le_self (2*m)
  have hX : 1 ≤ inputSize m b := by unfold inputSize;omega
  have hmX : m ≤ inputSize m b := by unfold inputSize;omega
  have hB : b+40*m+40+Nat.clog 2 (m+1)+Nat.clog 2 (2*m)+1 ≤ 43*inputSize m b := by
    unfold inputSize;omega
  have hmul : m*(43*inputSize m b) ≤ inputSize m b*(43*inputSize m b) := Nat.mul_le_mul_right _ hmX
  have hmono:=Nat.add_le_add_left (Nat.mul_le_mul_left (8388608*m) hB) m
  have hSq : inputSize m b ≤ (inputSize m b)^2 := by nlinarith
  norm_num at hmono ⊢
  nlinarith only [hmono,hmX,hmul,hSq]

theorem recoveryDepth_bound (m b : ℕ) :
    NLABalancedRecoveryInverseExecution.recoveryDepth b m ≤ 40+2*Nat.clog 2 (inputSize m b) := by
  have hX:=Nat.le_pow_clog (by decide : 1<2) (inputSize m b)
  have hSq : (inputSize m b)^2 ≤ (2^(Nat.clog 2 (inputSize m b)))^2 := by nlinarith
  have hArg : m+8388608*m*(b+40*m+40+Nat.clog 2 (m+1)+Nat.clog 2 (2*m)+1) ≤
      2^(40+2*Nat.clog 2 (inputSize m b)) := by
    calc
      _ ≤ 2^40*(inputSize m b)^2 := recovery_argument_bound m b
      _ ≤ 2^40*(2^(Nat.clog 2 (inputSize m b)))^2 := Nat.mul_le_mul_left _ hSq
      _=2^(40+2*Nat.clog 2 (inputSize m b)) := by
        rw [←pow_mul,←pow_add];congr 1;omega
  exact Nat.clog_le_of_le_pow hArg

theorem recoveryDepth_le_logSize (m b : ℕ) :
    NLABalancedRecoveryInverseExecution.recoveryDepth b m ≤ 42*logSize m b := by
  have h:=recoveryDepth_bound m b
  unfold logSize;omega

theorem clog_scaled_bound (m b n : ℕ) (hn : n ≤ 16*inputSize m b) :
    Nat.clog 2 n ≤ 4+Nat.clog 2 (inputSize m b) := by
  apply Nat.clog_le_of_le_pow
  calc
    n ≤ 16*inputSize m b := hn
    _ ≤ 16*2^(Nat.clog 2 (inputSize m b)) := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _=2^(4+Nat.clog 2 (inputSize m b)) := by rw [pow_add];norm_num

theorem ceil_capacity_bound (n : ℕ) :
    0<2^(Nat.clog 2 n) ∧ 2^(Nat.clog 2 n) ≤ 2*max 1 n := by
  refine ⟨pow_pos (by decide) _,?_⟩
  by_cases hn : 1<n
  · have hK : 0<Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hn)
    have hBefore:=Nat.pow_pred_clog_lt_self (by decide : 1<2) hn
    have hBefore' : 2^(Nat.clog 2 n-1)<n := by
      simpa only [Nat.pred_eq_sub_one] using hBefore
    have hKsucc : Nat.clog 2 n=(Nat.clog 2 n-1)+1 := by omega
    rw [hKsucc,pow_succ]
    have h:=Nat.mul_lt_mul_of_pos_right hBefore' (by decide : 0<2)
    have hMax : max 1 n=n := max_eq_right (by omega)
    rw [hMax]
    omega
  · have hn1 : n ≤ 1 := by omega
    have hLog : Nat.clog 2 n=0 := Nat.eq_zero_of_le_zero
      (Nat.clog_le_of_le_pow (by simpa using hn1 : n ≤ 2^0))
    simp only [hLog,pow_zero]
    have hMax : 1 ≤ max 1 n := le_max_left _ _
    omega

theorem scaled_rpow_bound (c m n : ℕ) (hc : 1 ≤ c) (hn : n ≤ c*m) :
    (n:ℝ)^(3/2:ℝ) ≤ (c:ℝ)^2*mass m := by
  have hC : (1:ℝ) ≤ c := by exact_mod_cast hc
  calc
    (n:ℝ)^(3/2:ℝ) ≤ ((c:ℝ)*m)^(3/2:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
    _=(c:ℝ)^(3/2:ℝ)*mass m := by rw [Real.mul_rpow (by positivity) (by positivity)];rfl
    _ ≤ (c:ℝ)^2*mass m := by
      apply mul_le_mul_of_nonneg_right _ (by unfold mass;positivity)
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hC (by norm_num : (3/2:ℝ) ≤ 2)

theorem natural_le_mass (m : ℕ) (hm : 1 ≤ m) : (m:ℝ) ≤ mass m := by
  have h:=NLAPolynomialClientRuntime.natural_le_power 2 m hm
  have he : NLAPolynomialClientRuntime.exponent 2=(3/2:ℝ) := by
    norm_num [NLAPolynomialClientRuntime.exponent]
  simpa only [he,mass] using h

end NLABalancedRecoveryClockGeometry
end
