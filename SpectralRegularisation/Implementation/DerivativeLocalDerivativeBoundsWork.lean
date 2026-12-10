module

public import SpectralRegularisation.Implementation.DerivativeLocalRootBoundsWork
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic

@[expose] public section

/-! AI derivative factorial coefficients and reciprocal-root product bounds.
The factor identity is an explicit mathematical premise here; actual root
factorization and the final local-capture endpoint are separate. -/
noncomputable section
namespace NLADerivativeLocalDerivativeBounds
open scoped BigOperators
open NLADerivativeLocalRootBounds

theorem factored_coefficient_norm_bound (F : Polynomial ℂ) (c : ℂ) (d : ℕ)
    (a : Fin d → ℂ) (δ : ℝ) (ha : ∀ i, ‖a i‖ ≤ δ)
    (hF : (F : PowerSeries ℂ)=PowerSeries.C c*∏ i, (1-PowerSeries.C (a i)*PowerSeries.X)) (r : ℕ) :
    ‖F.coeff r‖ ≤ ‖c‖*(d.choose r : ℝ)*δ^r := by
  have h := coeff_norm_small_root_product_le (Finset.univ : Finset (Fin d)) a δ (fun i hi => ha i) r
  simp only [Finset.card_univ,Fintype.card_fin] at h
  calc
    ‖F.coeff r‖=‖c‖*‖PowerSeries.coeff r (∏ i, (1-PowerSeries.C (a i)*PowerSeries.X))‖ := by
      rw [← Polynomial.coeff_coe, hF, PowerSeries.coeff_C_mul, norm_mul]
    _ ≤ ‖c‖*((d.choose r : ℝ)*δ^r) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖c‖*(d.choose r : ℝ)*δ^r := by ring

theorem norm_iterate_derivative_coeff (p : Polynomial ℂ) (l r : ℕ) :
    ‖((Polynomial.derivative)^[l] p).coeff r‖ =
      (l.factorial : ℝ)*((l+r).choose l : ℝ)*‖p.coeff (l+r)‖ := by
  rw [Polynomial.coeff_iterate_derivative, Nat.descFactorial_eq_factorial_mul_choose]
  simp [nsmul_eq_mul, norm_mul, add_comm]

theorem original_coefficient_bound (p : Polynomial ℂ) (l d : ℕ)
    (a : Fin d → ℂ) (δ : ℝ) (ha : ∀ i, ‖a i‖ ≤ δ)
    (hF : (((Polynomial.derivative)^[l] p) : PowerSeries ℂ)=
      PowerSeries.C (((Polynomial.derivative)^[l] p).coeff 0)*
        ∏ i, (1-PowerSeries.C (a i)*PowerSeries.X)) (r : ℕ) :
    ‖p.coeff (l+r)‖*((l+r).choose l : ℝ) ≤ ‖p.coeff l‖*(d.choose r : ℝ)*δ^r := by
  have h := factored_coefficient_norm_bound ((Polynomial.derivative)^[l] p) _ d a δ ha hF r
  rw [norm_iterate_derivative_coeff, norm_iterate_derivative_coeff] at h
  simp only [add_zero,Nat.choose_self,Nat.cast_one,mul_one] at h
  have hp : 0 < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hs : (l.factorial : ℝ)*(‖p.coeff (l+r)‖*((l+r).choose l : ℝ)) ≤
      (l.factorial : ℝ)*(‖p.coeff l‖*(d.choose r : ℝ)*δ^r) := by
    convert h using 1 <;> ring
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm (l.factorial : ℝ)] using hs)

end NLADerivativeLocalDerivativeBounds
end
