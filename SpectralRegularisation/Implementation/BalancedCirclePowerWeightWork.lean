module

public import SpectralRegularisation

@[expose] public section

/-! Balanced-circle recovery, manuscript lines600--609.  These are exact
field/norm facts; no root table, inverse, power table or numerical filter is
supplied as a runtime primitive.  The denominator power may be arbitrarily
large: this file asserts no array allocation or execution cost. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedCirclePowerWeight
open Polynomial

def weightedPower (z : ℂ) (N j : ℕ) : ℂ := z^j/(1+z^N)

theorem denominator_ne_zero (z : ℂ) (N : ℕ) (hN : 0<N) (hz : ‖z‖≠1) :
    (1:ℂ)+z^N≠0 := by
  intro h
  have hp : z^N=-(1:ℂ) := by linear_combination h
  have hn : ‖z‖^N=(1:ℝ)^N := by
    simpa only [norm_pow,norm_neg,norm_one,one_pow] using congrArg norm hp
  exact hz ((pow_left_inj₀ (norm_nonneg z) (by norm_num) (Nat.ne_of_gt hN)).mp hn)

theorem separated_norm_ne_one (sigma : ℝ) (hsigma : 0<sigma) (z : ℂ)
    (h : ‖z‖≤1-sigma ∨ 1+sigma≤‖z‖) : ‖z‖≠1 := by
  rcases h with h|h <;> intro heq <;> linarith

theorem denominator_isCoprime (S : ℂ[X]) (N : ℕ) (hN : 0<N)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖≠1) : IsCoprime S (1+X^N) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ S (1+X^N)).2
  intro z
  by_cases h : S.eval z=0
  · right
    simpa [Polynomial.aeval_def]
      using denominator_ne_zero z N hN (hRoots z h)
  · left
    simpa using h

theorem separated_denominator_isCoprime (S : ℂ[X]) (N : ℕ) (hN : 0<N)
    (sigma : ℝ) (hsigma : 0<sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖≤1-sigma ∨ 1+sigma≤‖z‖) :
    IsCoprime S (1+X^N) := by
  exact denominator_isCoprime S N hN (fun z hz=>separated_norm_ne_one sigma hsigma z (hRoots z hz))

theorem norm_one_add_lower (w : ℂ) : 1-‖w‖≤‖1+w‖ := by
  have h:=norm_sub_le ((1:ℂ)+w) w
  simp only [add_sub_cancel_right,norm_one] at h
  linarith

theorem reciprocal_one_add_bound (w : ℂ) (hSmall : ‖w‖≤(1:ℝ)/2) :
    ‖(1:ℂ)/(1+w)‖≤2 := by
  have hLower:=norm_one_add_lower w
  have hPos : 0<‖(1:ℂ)+w‖ := by linarith
  rw [norm_div,norm_one]
  apply (div_le_iff₀ hPos).2
  linarith

theorem reciprocal_one_add_error (w : ℂ) (hSmall : ‖w‖≤(1:ℝ)/2) :
    ‖(1:ℂ)/(1+w)-1‖≤2*‖w‖ := by
  have hLower:=norm_one_add_lower w
  have hPos : 0<‖(1:ℂ)+w‖ := by linarith
  have hNe : (1:ℂ)+w≠0 := norm_pos_iff.mp hPos
  have hIdentity : (1:ℂ)/(1+w)-1=-w/(1+w) := by field_simp;ring
  rw [hIdentity,norm_div,norm_neg]
  apply (div_le_iff₀ hPos).2
  nlinarith [norm_nonneg w]

theorem inner_weight_error (z : ℂ) (N j : ℕ) (hUnit : ‖z‖≤1)
    (hSmall : ‖z‖^N≤(1:ℝ)/2) :
    ‖weightedPower z N j-z^j‖≤2*‖z‖^N := by
  have hSmall' : ‖z^N‖≤(1:ℝ)/2 := by simpa only [norm_pow] using hSmall
  have hIdentity : weightedPower z N j-z^j=z^j*((1:ℂ)/(1+z^N)-1) := by
    unfold weightedPower
    ring
  rw [hIdentity,norm_mul,norm_pow]
  have hError:=reciprocal_one_add_error (z^N) hSmall'
  rw [norm_pow] at hError
  calc
    ‖z‖^j*‖(1:ℂ)/(1+z^N)-1‖≤1*(2*‖z‖^N) :=
      mul_le_mul (pow_le_one₀ (norm_nonneg z) hUnit) hError (norm_nonneg _) (by norm_num)
    _=2*‖z‖^N := one_mul _

theorem outer_weight_bound (z : ℂ) (N j : ℕ) (hUnit : 1≤‖z‖)
    (hj : j≤N) (hLarge : 2≤‖z‖^N) :
    ‖weightedPower z N j‖≤2/(‖z‖^(N-j)) := by
  have hLower : ‖z‖^N-1≤‖(1:ℂ)+z^N‖ := by
    have h:=norm_sub_le ((1:ℂ)+z^N) 1
    simp only [add_sub_cancel_left,norm_one,norm_pow] at h
    linarith
  have hDen : 0<‖(1:ℂ)+z^N‖ := by linarith
  have hz : 0<‖z‖ := lt_of_lt_of_le zero_lt_one hUnit
  have hPow : 0<‖z‖^(N-j) := pow_pos hz _
  have hIdentity : ‖z‖^j*‖z‖^(N-j)=‖z‖^N := by
    rw [←pow_add,Nat.add_sub_of_le hj]
  rw [weightedPower,norm_div,norm_pow]
  apply (div_le_div_iff₀ hDen hPow).2
  nlinarith

end NLABalancedCirclePowerWeight
end
