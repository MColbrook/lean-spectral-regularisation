module

public import SpectralRegularisation.Implementation.DerivativeLocalDerivativeBoundsWork
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section

/-! AI bridge from a genuine polynomial root factorization to coefficient
bounds. Constructing that factorization from the actual root multiset is
separate and is not assumed to have been executed. -/
noncomputable section
namespace NLADerivativeRootFactorAdapter
open scoped BigOperators
open NLADerivativeLocalDerivativeBounds

theorem normalized_factor_to_series (F : Polynomial ℂ) (d : ℕ) (b : Fin d → ℂ)
    (hFactor : F=Polynomial.C (F.coeff 0)*
      ∏ i, (1-Polynomial.C ((b i)⁻¹)*Polynomial.X)) :
    (F : PowerSeries ℂ)=PowerSeries.C (F.coeff 0)*
      ∏ i, (1-PowerSeries.C ((b i)⁻¹)*PowerSeries.X) := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* PowerSeries ℂ) hFactor
  simpa only [map_mul,map_prod,map_sub,map_one,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X] using h

theorem reciprocal_root_norm_le (z : ℂ) (R : ℝ) (hR : 0 < R) (hz : R ≤ ‖z‖) :
    ‖z⁻¹‖ ≤ 1/R := by
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hR hz

theorem coefficient_bound_from_root_factorization (F : Polynomial ℂ) (d : ℕ)
    (b : Fin d → ℂ) (R : ℝ) (hR : 0 < R) (hb : ∀ i, R ≤ ‖b i‖)
    (hFactor : F=Polynomial.C (F.coeff 0)*
      ∏ i, (1-Polynomial.C ((b i)⁻¹)*Polynomial.X)) (r : ℕ) :
    ‖F.coeff r‖ ≤ ‖F.coeff 0‖*(d.choose r : ℝ)*(1/R)^r := by
  exact factored_coefficient_norm_bound F (F.coeff 0) d (fun i => (b i)⁻¹) (1/R)
    (fun i => reciprocal_root_norm_le (b i) R hR (hb i))
    (normalized_factor_to_series F d b hFactor) r

end NLADerivativeRootFactorAdapter
end
