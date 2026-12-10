module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentDataWork

@[expose] public section

/-! The moment error is bounded by epsilon times squared coefficient
one-norm, without division by a tail norm. Thus cancellation and empty
feature sets do not invalidate the finite error contraction. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem entry_error_contraction {m : ℕ} (M N : Fin m → Fin m → ℂ)
    (c : Fin m → ℂ) (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hM : ∀ j l, ‖M j l-N j l‖ ≤ epsilon) :
    |(quadraticForm M c).re-(quadraticForm N c).re| ≤
      epsilon*(∑ j, ‖c j‖)^2 := by
  have hDiff : quadraticForm M c-quadraticForm N c=
      ∑ j,∑ l,star (c j)*(M j l-N j l)*c l := by
    simp only [quadraticForm,mul_sub,sub_mul,Finset.sum_sub_distrib]
  calc
    |(quadraticForm M c).re-(quadraticForm N c).re|=
        |(quadraticForm M c-quadraticForm N c).re| := by rw [Complex.sub_re]
    _ ≤ ‖quadraticForm M c-quadraticForm N c‖ := Complex.abs_re_le_norm _
    _ = ‖∑ j,∑ l,star (c j)*(M j l-N j l)*c l‖ := by rw [hDiff]
    _ ≤ ∑ j,‖∑ l,star (c j)*(M j l-N j l)*c l‖ := norm_sum_le _ _
    _ ≤ ∑ j,∑ l,‖star (c j)*(M j l-N j l)*c l‖ :=
      Finset.sum_le_sum (fun j _=>norm_sum_le _ _)
    _ ≤ ∑ j,∑ l,‖c j‖*epsilon*‖c l‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l _
      simp only [norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM j l) (norm_nonneg _)) (norm_nonneg _)
    _ = epsilon*(∑ j, ‖c j‖)^2 := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring

end NLALocalIterationMixedMomentContraction
end
