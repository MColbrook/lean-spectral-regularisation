module

/- Kernel-checked adequacy of the computed derivative precision request.
   Integer powers/logs in these assertions are mathematical specifications;
   their finite runtime computation is proved separately. -/
public import SpectralRegularisation.Implementation.RootPrecisionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionDomain
open NLARootPrecisionProgram NLARootRadiusEndpoints

def derivativeAccuracy (m scale b : ℕ) : ℝ := threshold (precisionB m b)/(100*(scale:ℝ))

theorem threshold_divide_eight (B : ℕ) : threshold B=(1/2:ℝ)^B/8 := by
  unfold threshold
  rw [pow_add]
  norm_num
  ring

theorem threshold_times_power (B : ℕ) : threshold B*(2:ℝ)^B=1/8 := by
  have h : (1/2:ℝ)^B*(2:ℝ)^B=1 := by rw [←mul_pow];norm_num
  rw [threshold_divide_eight]
  nlinarith only [h]

theorem threshold_inverse (B : ℕ) : (threshold B)⁻¹=8*(2:ℝ)^B := by
  have hp : 0<threshold B := by unfold threshold;positivity
  apply mul_left_cancel₀ hp.ne'
  rw [mul_inv_cancel₀ hp.ne']
  have h := threshold_times_power B
  nlinarith only [h]

theorem derivativeAccuracy_positive (m scale b : ℕ) (hs : 0<scale) :
    0<derivativeAccuracy m scale b := by unfold derivativeAccuracy threshold;positivity

theorem four_degree_over_accuracy (m d scale b : ℕ) :
    4*(d:ℝ)/derivativeAccuracy m scale b=(ceilInput d scale:ℝ)*(2:ℝ)^precisionB m b := by
  unfold derivativeAccuracy
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,threshold_inverse]
  simp only [ceilInput,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem requested_power_dominates (m d scale b : ℕ) :
    4*(d:ℝ)/derivativeAccuracy m scale b≤
      (2:ℝ)^(precisionB m b+Nat.clog 2 (ceilInput d scale)) := by
  rw [four_degree_over_accuracy,pow_add]
  have h : (ceilInput d scale:ℝ)≤(2:ℝ)^Nat.clog 2 (ceilInput d scale) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<(2:ℕ)) (ceilInput d scale)
  nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0:ℝ)≤2) (precisionB m b))]

theorem base_error_le_accuracy (m d scale b : ℕ) (hd : 0<d) (hs : 0<scale) :
    (1/2:ℝ)^(precisionB m b+Nat.clog 2 (ceilInput d scale)+1)≤derivativeAccuracy m scale b/(8*(d:ℝ)) := by
  let T := precisionB m b+Nat.clog 2 (ceilInput d scale)
  have ha : 0<derivativeAccuracy m scale b := derivativeAccuracy_positive m scale b hs
  have hDom : 4*(d:ℝ)≤(2:ℝ)^T*derivativeAccuracy m scale b :=
    (div_le_iff₀ ha).mp (requested_power_dominates m d scale b)
  have hHalf : (1/2:ℝ)^(T+1)*(2:ℝ)^T=1/2 := by
    have h : (1/2:ℝ)^T*(2:ℝ)^T=1 := by rw [←mul_pow];norm_num
    rw [pow_succ]
    nlinarith only [h]
  apply (le_div_iff₀ (by positivity : 0<8*(d:ℝ))).2
  calc
    _ = 2*(1/2:ℝ)^(T+1)*(4*(d:ℝ)) := by ring
    _ ≤ 2*(1/2:ℝ)^(T+1)*((2:ℝ)^T*derivativeAccuracy m scale b) :=
      mul_le_mul_of_nonneg_left hDom (by positivity)
    _ = 2*((1/2:ℝ)^(T+1)*(2:ℝ)^T)*derivativeAccuracy m scale b := by ring
    _ = derivativeAccuracy m scale b := by rw [hHalf];ring

theorem requested_coefficient_error (m d scale b : ℕ) (hd : 0<d) (hs : 0<scale) :
    (1/2:ℝ)^childExponent m d scale b≤(derivativeAccuracy m scale b/(8*(d:ℝ)))^d := by
  have h := base_error_le_accuracy m d scale b hd hs
  calc
    _ = ((1/2:ℝ)^(precisionB m b+Nat.clog 2 (ceilInput d scale)+1))^d := by
      simp only [childExponent,←pow_mul,Nat.mul_comm]
    _ ≤ _ := by gcongr

theorem ceilInput_depth_bound (d scale : ℕ) :
    Nat.clog 2 (ceilInput d scale)≤12+Nat.clog 2 d+Nat.clog 2 scale := by
  apply NLANaturalCeilLog.clog_le_of_le_power
  calc
    ceilInput d scale≤(2:ℕ)^12*2^(Nat.clog 2 d)*2^(Nat.clog 2 scale) := by
      unfold ceilInput
      gcongr
      · norm_num
      · exact Nat.le_pow_clog (by decide) d
      · exact Nat.le_pow_clog (by decide) scale
    _=2^(12+Nat.clog 2 d+Nat.clog 2 scale) := by rw [pow_add,pow_add]

theorem childExponent_bound (m d scale b : ℕ) :
    childExponent m d scale b≤d*(precisionB m b+13+Nat.clog 2 d+Nat.clog 2 scale) := by
  have h := ceilInput_depth_bound d scale
  unfold childExponent
  exact Nat.mul_le_mul_left d (by omega)

end NLARootPrecisionDomain
end
