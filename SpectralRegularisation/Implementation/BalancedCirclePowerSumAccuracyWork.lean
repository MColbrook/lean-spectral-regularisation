module

public import SpectralRegularisation.Implementation.BalancedCircleLaurentIdentityWork
public import SpectralRegularisation.Implementation.BalancedCircleRecoveryPrecisionWork

@[expose] public section

/-! All weighted Laurent power sums required by manuscript600--609 attain
the exact coefficient-recovery accuracy. Occurrence indices are ghost data;
the actual denominator inverse and row arrays are computed by the separate
fixed controller. This module does not claim factor/exp perturbation bounds. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedCirclePowerSumAccuracy
open Polynomial NLABrentKungTraceFunctional NLABrentKungLaurentAlgebra
open NLABalancedCirclePowerWeight NLABalancedCircleLaurentIdentity
open NLABalancedCircleRecoveryPrecision
open scoped BigOperators

theorem inner_uniform_error (sigma : ℝ) (hsigma : 0<sigma) (z : ℂ)
    (N m j : ℕ) (hInner : ‖z‖≤1-sigma) (hSmall : ((1+sigma)⁻¹)^N≤(1:ℝ)/2) :
    ‖weightedPower z N j-z^j‖≤2*((1+sigma)⁻¹)^(N-m) := by
  have hBase : 0<1+sigma := by linarith
  have hq0 : 0≤(1+sigma)⁻¹ := by positivity
  have hq1 : (1+sigma)⁻¹≤1 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hBase).2
    linarith
  have hZ : ‖z‖≤(1+sigma)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hBase).2
    have h:=mul_le_mul_of_nonneg_right hInner hBase.le
    nlinarith [sq_nonneg sigma]
  have hPow:=pow_le_pow_left₀ (norm_nonneg z) hZ N
  calc
    ‖weightedPower z N j-z^j‖≤2*‖z‖^N :=
      inner_weight_error z N j (by linarith) (hPow.trans hSmall)
    _≤2*((1+sigma)⁻¹)^N := mul_le_mul_of_nonneg_left hPow (by norm_num)
    _≤2*((1+sigma)⁻¹)^(N-m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by norm_num)

theorem outer_uniform_error (sigma : ℝ) (hsigma : 0<sigma) (z : ℂ)
    (N m j : ℕ) (hOuter : 1+sigma≤‖z‖) (hj : j ≤ m) (hm : m ≤ N)
    (hGrow : 2≤(1+sigma)^N) :
    ‖weightedPower z N j‖≤2*((1+sigma)⁻¹)^(N-m) := by
  have hBase : 0<1+sigma := by linarith
  have hz : 0<‖z‖ := lt_of_lt_of_le hBase hOuter
  have hq0 : 0≤(1+sigma)⁻¹ := by positivity
  have hq1 : (1+sigma)⁻¹≤1 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hBase).2
    linarith
  have hPow:=pow_le_pow_left₀ hBase.le hOuter N
  have hTailPow:=pow_le_pow_left₀ hBase.le hOuter (N-j)
  calc
    ‖weightedPower z N j‖≤2/(‖z‖^(N-j)) :=
      outer_weight_bound z N j (by linarith) (by omega) (hGrow.trans hPow)
    _≤2/((1+sigma)^(N-j)) := by
      apply (div_le_div_iff₀ (pow_pos hz _) (pow_pos hBase _)).2
      nlinarith
    _=2*((1+sigma)⁻¹)^(N-j) := by rw [div_eq_mul_inv,inv_pow]
    _≤2*((1+sigma)⁻¹)^(N-m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by norm_num)

theorem recovery_power_sum_accuracy (b m : ℕ) (hm : 2 ≤ m)
    (roots : Fin m→ℂ) (inside : Finset (Fin m)) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1≤(2:ℝ)^22*(m:ℝ)*sigma)
    (hInside : ∀ i∈inside,‖roots i‖≤1-sigma)
    (hOutside : ∀ i : Fin m,i∉inside → 1+sigma≤‖roots i‖)
    (h : ℂ[X])
    (hInverse : rootPolynomial roots∣
      ((1+X^(powerExponent b m))%(rootPolynomial roots))*h-1) :
    ∀ j : ℕ,j < m →
      ‖(laurentRow m (((rootPolynomial roots).derivative*h)%(rootPolynomial roots))
        (rootPolynomial roots)).coeff j-
        ∑ i,if i∈inside then (roots i)^j else 0‖≤
        ((1:ℝ)/2)^(recoveryBits b m) := by
  let N:=powerExponent b m
  have hNm : m≤N := by
    have h1:=threshold_ge_two_mul b m
    have h2:=exponent_ge_threshold b m
    omega
  have hNL : decayBlock m≤N := by
    have h1:=exponent_tail_length b m
    have ht : 1≤decayRounds b m := by unfold decayRounds;omega
    have hMul : decayBlock m≤decayBlock m*decayRounds b m := by nlinarith
    exact hMul.trans (h1.trans (Nat.sub_le (powerExponent b m) m))
  have hBase : 0<1+sigma := by linarith
  have hq0 : 0≤(1+sigma)⁻¹ := by positivity
  have hq1 : (1+sigma)⁻¹≤1 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hBase).2
    linarith
  have hSmall : ((1+sigma)⁻¹)^N≤(1:ℝ)/2 :=
    (pow_le_pow_of_le_one hq0 hq1 hNL).trans (block_decay m sigma hsigma hGap)
  have hGrow : 2≤(1+sigma)^N := by
    have h1:=block_growth m sigma hsigma hGap
    have h2:=pow_le_pow_right₀ (by linarith : 1≤1+sigma) hNL
    linarith
  intro j hj
  rw [weighted_laurent_coefficient roots N j hj h hInverse,←Finset.sum_sub_distrib]
  have hBound : ‖∑ i : Fin m,(weightedPower (roots i) N j-
      (if i∈inside then (roots i)^j else 0))‖≤
      ∑ _i : Fin m,2*((1+sigma)⁻¹)^(N-m) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i∈inside
    · simp only [if_pos hi]
      exact inner_uniform_error sigma hsigma (roots i) N m j (hInside i hi) hSmall
    · simp only [if_neg hi,sub_zero]
      exact outer_uniform_error sigma hsigma (roots i) N m j (hOutside i hi) (by omega) hNm hGrow
  have hSum : (∑ _i : Fin m,2*((1+sigma)⁻¹)^(N-m))=
      2*(m:ℝ)*((1+sigma)⁻¹)^(N-m) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hSum] at hBound
  exact hBound.trans (dyadic_tail_accuracy b m sigma hsigma hGap)

end NLABalancedCirclePowerSumAccuracy
end
