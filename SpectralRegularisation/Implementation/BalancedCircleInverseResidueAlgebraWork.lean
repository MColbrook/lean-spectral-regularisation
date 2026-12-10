module

public import SpectralRegularisation.Implementation.BalancedCircleLaurentIdentityWork

@[expose] public section

/-! Algebra between the executed denominator/GCD and the compact Laurent
source. Reduction preserves the genuine inverse divisibility relation,
including repeated roots; no separability or pointwise-inverse shortcut. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedCircleInverseResidueAlgebra
open Polynomial NLABalancedCirclePowerWeight NLABalancedCircleLaurentIdentity

theorem separated_residue_coprime (S : ℂ[X]) (N : ℕ) (hN : 0<N)
    (sigma : ℝ) (hsigma : 0<sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖≤1-sigma ∨ 1+sigma≤‖z‖) :
    IsCoprime S ((1+X^N)%S) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ S ((1+X^N)%S)).2
  intro z
  by_cases hz : S.eval z=0
  · right
    have hn:=denominator_ne_zero z N hN
      (separated_norm_ne_one sigma hsigma z (hRoots z hz))
    have hEval : (((1+X^N)%S).eval z)≠0 := by
      rw [eval_mod_at_root S (1+X^N) z hz]
      simpa only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X] using hn
    simpa [Polynomial.aeval_def] using hEval
  · left
    simpa using hz

theorem inverse_mod_congruence (S D B : ℂ[X]) (hInverse : S∣D*B-1) :
    S∣D*(B%S)-1 := by
  have hDifference : S∣B-B%S := by
    refine ⟨B/S,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring
  have hProduct : S∣D*(B-B%S) := dvd_mul_of_dvd_right hDifference D
  convert dvd_sub hInverse hProduct using 1 <;> ring

theorem inverse_modByMonic_congruence (S D B : ℂ[X]) (hInverse : S∣D*B-1) :
    S∣D*(B%ₘS)-1 := by
  have hDifference : S∣B-B%ₘS := by
    refine ⟨B/ₘS,?_⟩
    linear_combination -(Polynomial.modByMonic_add_div B S)
  have hProduct : S∣D*(B-B%ₘS) := dvd_mul_of_dvd_right hDifference D
  convert dvd_sub hInverse hProduct using 1 <;> ring

end NLABalancedCircleInverseResidueAlgebra
end
