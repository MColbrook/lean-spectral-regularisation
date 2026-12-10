module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixWork
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

/-! Seed characteristic-coefficient bounds. The product bound is proved by
coefficient recurrence; no numerical evaluation or root oracle supports it. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientBounds
open DeterministicSpectralRegularisation Polynomial NLARootSeedCoefficientMatrix
open scoped Matrix.Norms.L2Operator

theorem prod_linear_coefficient_bound (zs : Multiset ℂ) :
    (∀ z ∈ zs, ‖z‖ ≤ 2) → ∀ j : ℕ,
    ‖((zs.map (fun z => X-C z)).prod).coeff j‖ ≤ (3:ℝ)^zs.card := by
  induction zs using Multiset.induction_on with
  | empty =>
    intro hz j
    cases j <;> simp [Polynomial.coeff_one]
  | @cons z zs ih =>
    intro hz j
    have hzn : ‖z‖ ≤ 2 := hz z (by simp)
    have hzs : ∀ w ∈ zs, ‖w‖ ≤ 2 := fun w hw => hz w (by simp [hw])
    have hi := ih hzs
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,sub_mul]
    cases j with
    | zero =>
      simp only [coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg,norm_mul]
      calc
        _ ≤ 2*(3:ℝ)^zs.card := mul_le_mul hzn (hi 0) (norm_nonneg _) (by norm_num)
        _ ≤ (3:ℝ)^zs.card*3 := by nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3) zs.card]
    | succ j =>
      simp only [coeff_sub,coeff_X_mul,coeff_C_mul]
      calc
        _ ≤ ‖((zs.map (fun z => X-C z)).prod).coeff j‖+
            ‖z‖*‖((zs.map (fun z => X-C z)).prod).coeff (j+1)‖ := by
              simpa only [norm_mul] using norm_sub_le
                (((zs.map (fun z => X-C z)).prod).coeff j)
                (z*((zs.map (fun z => X-C z)).prod).coeff (j+1))
        _ ≤ (3:ℝ)^zs.card+2*(3:ℝ)^zs.card :=
          add_le_add (hi j) (mul_le_mul hzn (hi (j+1)) (norm_nonneg _) (by norm_num))
        _ = (3:ℝ)^zs.card*3 := by ring

theorem charpoly_coefficient_bound {n : ℕ} (H : CMatrix n) (hH : ‖H‖ ≤ 2)
    (j : ℕ) : ‖H.charpoly.coeff j‖ ≤ (3:ℝ)^n := by
  have hs := IsAlgClosed.splits H.charpoly
  have hc : H.charpoly.roots.card=n := by
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
      (Polynomial.splits_iff_card_roots.mp hs)
  have hr : ∀ z ∈ H.charpoly.roots, ‖z‖ ≤ 2 := by
    intro z hz
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm H z
      ((Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero).mp hz)).trans hH
  have hb := prod_linear_coefficient_bound H.charpoly.roots hr j
  rw [← hs.eq_prod_roots_of_monic (Matrix.charpoly_monic H),hc] at hb
  exact hb

theorem candidateCoefficientMatrix_norm_le_six_pow {n : ℕ} (H : CMatrix n)
    (hH : ‖H‖ ≤ 2) : ‖candidateCoefficientMatrix H‖ ≤ (n:ℝ)^2*(6:ℝ)^n := by
  have h := candidateCoefficientMatrix_norm_le H hH ((3:ℝ)^n) (by positivity)
    (fun j _ => charpoly_coefficient_bound H hH j)
  convert h using 1
  rw [show (6:ℝ)^n=(2:ℝ)^n*(3:ℝ)^n by rw [← mul_pow]; norm_num]
  ring

end NLARootSeedCoefficientBounds
end
