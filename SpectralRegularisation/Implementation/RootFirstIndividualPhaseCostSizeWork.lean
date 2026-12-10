module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseDataWork
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Kernel-checked common size/log bound for all actual first-phase
polynomial work. The deliberately generous constant is uniform in n. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase

def commonSize (n : ℕ) : ℕ := 65536*(n+1)
def rate (n : ℕ) : ℝ := (n+1:ℝ)^2*((Nat.clog 2 (n+1):ℝ)+2)^4
def sizeConstant : ℝ := (10:ℝ)^4*(65536:ℝ)^2

theorem sizeConstant_positive : 0 < sizeConstant := by norm_num [sizeConstant]

theorem rate_one (n : ℕ) : 1 ≤ rate n := by
  have hN : (1:ℝ) ≤ (n:ℝ)+1 := by have h:=Nat.cast_nonneg n (α:=ℝ);linarith
  have hL : (1:ℝ) ≤ (Nat.clog 2 (n+1):ℝ)+2 := by
    have h:=Nat.cast_nonneg (Nat.clog 2 (n+1)) (α:=ℝ)
    linarith
  have hn:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hN 2
  have hl:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL 4
  dsimp only [rate]
  nlinarith only [hn,hl]

theorem common_log (n : ℕ) : Nat.clog 2 (commonSize n) ≤ Nat.clog 2 (n+1)+16 := by
  apply Nat.clog_le_of_le_pow
  calc
    commonSize n ≤ 65536*2^Nat.clog 2 (n+1) :=
      Nat.mul_le_mul_left 65536 (Nat.le_pow_clog (by decide) (n+1))
    _=2^(Nat.clog 2 (n+1)+16) := by rw [pow_add];norm_num;ring

theorem small_log {n u : ℕ} (hu : u ≤ commonSize n) :
    Nat.clog 2 u ≤ Nat.clog 2 (n+1)+16 :=
  (Nat.clog_mono_right 2 hu).trans (common_log n)

theorem small_rpow {n u : ℕ} (hu : 1 ≤ u) (hU : u ≤ commonSize n)
    (gamma : ℝ) (hGamma : gamma ≤ 2) :
    (u:ℝ)^gamma ≤ (65536:ℝ)^2*(n+1:ℝ)^2 := by
  have hOne : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hP : (u:ℝ)^gamma ≤ (u:ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOne hGamma
  have hR : (u:ℝ)^2 ≤ (commonSize n:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hU) 2
  exact (hP.trans hR).trans_eq (by simp only [commonSize,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_pow])

theorem log_power_bound {n u e : ℕ} (hu : 1 ≤ u) (hU : u ≤ commonSize n)
    (he : e ≤ 4) (gamma : ℝ) (hGamma : gamma ≤ 2) :
    ((Nat.clog 2 u:ℝ)+4)^e*(u:ℝ)^gamma ≤ sizeConstant*rate n := by
  have hLog : (Nat.clog 2 u:ℝ) ≤ (Nat.clog 2 (n+1):ℝ)+16 := by
    exact_mod_cast small_log hU
  have hBase : (1:ℝ) ≤ (Nat.clog 2 (n+1):ℝ)+2 := by
    have h:=Nat.cast_nonneg (Nat.clog 2 (n+1)) (α:=ℝ)
    linarith
  have hL : (Nat.clog 2 u:ℝ)+4 ≤ 10*((Nat.clog 2 (n+1):ℝ)+2) := by
    have hK:=Nat.cast_nonneg (Nat.clog 2 (n+1)) (α:=ℝ)
    linarith
  have hPow:=pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Nat.clog 2 u:ℝ)+4) hL e
  rw [mul_pow] at hPow
  have hTen : (10:ℝ)^e ≤ (10:ℝ)^4 := pow_le_pow_right₀ (by norm_num) he
  have hLP : ((Nat.clog 2 (n+1):ℝ)+2)^e ≤ ((Nat.clog 2 (n+1):ℝ)+2)^4 :=
    pow_le_pow_right₀ hBase he
  have hLogBound : ((Nat.clog 2 u:ℝ)+4)^e ≤
      (10:ℝ)^4*((Nat.clog 2 (n+1):ℝ)+2)^4 :=
    hPow.trans (mul_le_mul hTen hLP (by positivity) (by positivity))
  calc
    ((Nat.clog 2 u:ℝ)+4)^e*(u:ℝ)^gamma ≤
        ((10:ℝ)^4*((Nat.clog 2 (n+1):ℝ)+2)^4)*((65536:ℝ)^2*(n+1:ℝ)^2) :=
      mul_le_mul hLogBound (small_rpow hu hU gamma hGamma)
        (Real.rpow_nonneg (Nat.cast_nonneg u) gamma) (by positivity)
    _=sizeConstant*rate n := by unfold sizeConstant rate;ring

end NLARootFirstIndividualPhase
end
