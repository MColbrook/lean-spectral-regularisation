module

public import SpectralRegularisation.Implementation.DerivativeLocalQuotientWork
public import SpectralRegularisation.Implementation.DerivativeLocalDerivativeBoundsWork
public import SpectralRegularisation.Implementation.DerivativeLocalCancellationWork
public import Mathlib.Tactic

@[expose] public section

/-! AI assembly of the exact coefficient contradiction on the unit disk.
An actual normalized reciprocal-root factorization is still an explicit
premise at this boundary; root-exclusion construction is the next bridge. -/
noncomputable section
namespace NLADerivativeLocalContradiction
open scoped BigOperators
open NLADerivativeLocalSeriesBounds NLADerivativeLocalQuotient
  NLADerivativeLocalDerivativeBounds NLADerivativeLocalCancellation

theorem inverse_product_constant_one (l : ℕ) (a : Fin (l+1) → ℂ) :
    PowerSeries.coeff 0 (∏ i, geometric (a i))=1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_prod]
  apply Finset.prod_eq_one
  intro i hi
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_geometric]
  simp

theorem local_derivative_exclusion_impossible (l d : ℕ) (hd : 0 < d)
    (p s : Polynomial ℂ) (a : Fin (l+1) → ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hDegree : p.natDegree=l+d) (hQuotientDegree : s.natDegree<d)
    (ha : ∀ i, ‖a i‖ ≤ 1)
    (hD0 : ((Polynomial.derivative)^[l] p).coeff 0≠0)
    (b : Fin d → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1/(2*(d:ℝ)))
    (hD : (((Polynomial.derivative)^[l] p) : PowerSeries ℂ)=
      PowerSeries.C (((Polynomial.derivative)^[l] p).coeff 0)*
        ∏ i, (1-PowerSeries.C (b i)*PowerSeries.X)) : False := by
  have hAl : p.coeff l≠0 := by
    intro hzero
    apply hD0
    simp [Polynomial.coeff_iterate_derivative,hzero]
  apply cancellation_impossible d hd (fun r => p.coeff (l+r))
    (fun r => PowerSeries.coeff r (∏ i, geometric (a i)))
    (by simpa using hAl) (inverse_product_constant_one l a)
    (local_coefficient_cancellation l d a p s hFactor hDegree hQuotientDegree)
  intro r hr
  have hH := coeff_norm_inverse_product_le_choose l a ha r
  have hA := original_coefficient_bound p l d b (1/(2*(d:ℝ))) hb hD r
  calc
    ‖p.coeff (l+r)*PowerSeries.coeff r (∏ i, geometric (a i))‖
        =‖p.coeff (l+r)‖*‖PowerSeries.coeff r (∏ i, geometric (a i))‖ := norm_mul _ _
    _ ≤ ‖p.coeff (l+r)‖*((l+r).choose l : ℝ) := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
    _ ≤ ‖p.coeff l‖*(d.choose r : ℝ)*(1/(2*(d:ℝ)))^r := hA

end NLADerivativeLocalContradiction
end
