module

public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootCubicMainLogRate

theorem recursive_quartic_dimension {N m d : ℕ} (pos : 1≤N)
    (first : m^1000≤N^947) (second : d^50≤m^39) : d^4≤N^3 := by
  have a : d^50000≤N^36933 := calc
    _ = (d^50)^1000:=by rw [←pow_mul]
    _ ≤ (m^39)^1000:=Nat.pow_le_pow_left second _
    _ = (m^1000)^39:=by rw [←pow_mul,←pow_mul]
    _ ≤ (N^947)^39:=Nat.pow_le_pow_left first _
    _ = _:=by rw [←pow_mul]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (50000:ℕ)≠0)).mp
  calc
    (d^4)^50000=(d^50000)^4:=by rw [←pow_mul,←pow_mul]
    _ ≤ (N^36933)^4:=Nat.pow_le_pow_left a _
    _ = N^147732:=by rw [←pow_mul]
    _ ≤ N^150000:=Nat.pow_le_pow_right pos (by decide)
    _ = (N^3)^50000:=by rw [←pow_mul]

theorem recursive_quartic_charge {N m d : ℕ} {δ K : ℝ} (hn : 2≤N) (hd : 1≤d) (size : d≤N)
    (first : m^1000≤N^947) (second : d^50≤m^39) (positive : 0<δ) (small : δ≤1) (hK : 0≤K) :
    K*(d:ℝ)^4*(Real.log ((d:ℝ)/(δ/4096)))^12≤(K*13^12)*(N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12 := by
  have dp : (0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
  have dr : (d:ℝ)≤N:=by exact_mod_cast size
  have nratio : (2:ℝ)≤(N:ℝ)/δ:=ratio_ge_two N δ hn positive small
  have logFloor:=Real.log_le_log (by norm_num : (0:ℝ)<2) nratio
  have d1 : (1:ℝ)≤(d:ℝ)/δ:=by
    apply (le_div_iff₀ positive).mpr
    have lo : (1:ℝ)≤d:=by exact_mod_cast hd
    linarith only [lo,small]
  have logCmp:=Real.log_le_log (div_pos dp positive) (div_le_div_of_nonneg_right dr positive.le)
  have h : Real.log ((d:ℝ)/(δ/4096))=12*Real.log 2+Real.log ((d:ℝ)/δ):=by
    rw [show (d:ℝ)/(δ/4096)=(2:ℝ)^12*((d:ℝ)/δ) by ring,Real.log_mul (by norm_num) (div_ne_zero dp.ne' positive.ne'),Real.log_pow]
    norm_num
  have bound : Real.log ((d:ℝ)/(δ/4096))≤13*Real.log ((N:ℝ)/δ):=by linarith only [h,logFloor,logCmp]
  have nonneg : 0≤Real.log ((d:ℝ)/(δ/4096)):=by
    rw [h];have :=Real.log_nonneg d1;have:=Real.log_pos (by norm_num : (1:ℝ)<2);positivity
  have lp:=pow_le_pow_left₀ nonneg bound 12
  have mag : (d:ℝ)^4≤(N:ℝ)^3:=by exact_mod_cast recursive_quartic_dimension (by omega : 1≤N) first second
  calc
    _ ≤ K*(N:ℝ)^3*(13*Real.log ((N:ℝ)/δ))^12:=mul_le_mul (mul_le_mul_of_nonneg_left mag hK) lp (by positivity) (by positivity)
    _ = _:=by rw [mul_pow];ring

#print axioms recursive_quartic_dimension
#print axioms recursive_quartic_charge
end NLARootTerminalClock
end
