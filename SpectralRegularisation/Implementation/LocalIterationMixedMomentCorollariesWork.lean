module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGramWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentErrorWork

@[expose] public section

/-! Explicit finite Gram-error corollaries. Their entrywise moment
error and coefficient bounds remain obligations of the actual producer. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem gram_moment_error {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (M : Fin m → Fin m → ℂ)
    (c : Fin m → ℂ) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hM : ∀ j l, ‖M j l-gramMoment R F j l‖ ≤ epsilon) :
    |(quadraticForm M c).re-vectorSquare (synthesizedVector R F c)| ≤
      epsilon*(∑ j, ‖c j‖)^2 := by
  rw [←gram_quadratic_identity R F c]
  exact entry_error_contraction M (gramMoment R F) c epsilon he hM

theorem bounded_coefficients_error {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (M : Fin m → Fin m → ℂ)
    (c : Fin m → ℂ) (epsilon A : ℝ) (he : 0 ≤ epsilon) (hA : 0 ≤ A)
    (hM : ∀ j l, ‖M j l-gramMoment R F j l‖ ≤ epsilon)
    (hc : ∀ j, ‖c j‖ ≤ A) :
    |(quadraticForm M c).re-vectorSquare (synthesizedVector R F c)| ≤
      epsilon*((m:ℝ)*A)^2 := by
  apply (gram_moment_error R F M c epsilon he hM).trans
  apply mul_le_mul_of_nonneg_left _ he
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) _ 2
  have hSum : (∑ j : Fin m, ‖c j‖) ≤ ∑ _j : Fin m, A:=Finset.sum_le_sum (fun j _=>hc j)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    hSum

end NLALocalIterationMixedMomentContraction
end
