module

public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork
public import SpectralRegularisation.Implementation.RootGlobalExponentBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

/-- The root solver's dimension exponent leaves room for its logarithms.
Precision and address growth must supply the explicit logarithmic premise. -/
theorem batch_root_log_power_absorption {N L J a b c : ℝ} (n1 : 1≤N) (l1 : 1≤L)
    (j0 : 0≤J) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (budget : J≤a+b*Real.log N+c*Real.log L) :
    N^((19:ℝ)/10)*J^12≤(a+300*b+(12/11)*c)^12*N^(97/50:ℝ)*L^11 := by
  have n0 : 0≤N:=by linarith only [n1]
  have l0 : 0≤L:=by linarith only [l1]
  have np : 0<N:=by linarith only [n1]
  have rn : 1≤N^((1:ℝ)/300):=Real.one_le_rpow n1 (by norm_num)
  have rl : 1≤L^((11:ℝ)/12):=Real.one_le_rpow l1 (by norm_num)
  have hN:=Real.log_le_rpow_div n0 (by norm_num : (0:ℝ)<1/300)
  have hL:=Real.log_le_rpow_div l0 (by norm_num : (0:ℝ)<11/12)
  have rN : 0≤N^((1:ℝ)/300):=(by norm_num : (0:ℝ)≤1).trans rn
  have rL : 0≤L^((11:ℝ)/12):=(by norm_num : (0:ℝ)≤1).trans rl
  have product : 1≤N^((1:ℝ)/300)*L^((11:ℝ)/12):=by
    calc
      1 ≤ L^((11:ℝ)/12) := rl
      _ ≤ N^((1:ℝ)/300)*L^((11:ℝ)/12) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right rn rL
  have ha:=mul_le_mul_of_nonneg_left product a0
  have hb:=(mul_le_mul_of_nonneg_left hN b0).trans
    (le_mul_of_one_le_right (mul_nonneg b0 (by positivity)) rl)
  have hc:=(mul_le_mul_of_nonneg_left hL c0).trans
    (le_mul_of_one_le_left (mul_nonneg c0 (by positivity)) rn)
  have upper : J≤(a+300*b+(12/11)*c)*N^((1:ℝ)/300)*L^((11:ℝ)/12):=by
    norm_num only [div_eq_mul_inv,one_div,inv_div] at hb hc
    nlinarith only [budget,ha,hb,hc]
  have pp:=pow_le_pow_left₀ j0 upper 12
  have major:=mul_le_mul_of_nonneg_left pp (Real.rpow_nonneg n0 ((19:ℝ)/10))
  have nn : (N^((1:ℝ)/300))^12=N^((1:ℝ)/25):=by
    rw [←Real.rpow_mul_natCast n0]
    norm_num
  have ll : (L^((11:ℝ)/12))^12=L^11:=by
    rw [←Real.rpow_mul_natCast l0]
    norm_num
  rw [mul_pow,mul_pow,nn,ll] at major
  calc
    N^((19:ℝ)/10)*J^12 ≤ N^((19:ℝ)/10)*((a+300*b+(12/11)*c)^12*N^((1:ℝ)/25)*L^11):=major
    _ = (a+300*b+(12/11)*c)^12*(N^((19:ℝ)/10)*N^((1:ℝ)/25))*L^11:=by ring
    _ = _ :=by rw [←Real.rpow_add np];norm_num

#print axioms batch_root_log_power_absorption
end NLARootIndividualReference
end
