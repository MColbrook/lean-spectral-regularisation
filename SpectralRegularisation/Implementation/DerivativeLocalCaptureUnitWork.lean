module

public import SpectralRegularisation.Implementation.DerivativeLocalContradictionWork
public import SpectralRegularisation.Implementation.DerivativeLocalDegreesWork
public import SpectralRegularisation.Implementation.DerivativeRootFactorAdapterWork
public import SpectralRegularisation.Implementation.ZeroFreeRootFactorizationWork
public import Mathlib.Tactic

@[expose] public section

/-! AI actual local derivative capture in the unit disk. No derivative root
list, inverse series, normalized-factor witness or coefficient bound is input. -/
noncomputable section
namespace NLADerivativeLocalCaptureUnit
open scoped BigOperators
open NLADerivativeLocalContradiction NLADerivativeLocalDegrees
  NLADerivativeRootFactorAdapter NLAZeroFreeRootFactorization

theorem unit_disk_capture_from_selected_factors (l d : ℕ) (hd : 0 < d)
    (p s : Polynomial ℂ) (hp : p≠0) (a : Fin (l+1) → ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hDegree : p.natDegree=l+d) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧ ‖z‖ ≤ 2*(d:ℝ) := by
  by_contra! hNo
  let D : Polynomial ℂ := (Polynomial.derivative)^[l] p
  have hD0 : D.coeff 0≠0 := by
    intro hz
    have hroot : D.IsRoot 0 := by
      rw [Polynomial.IsRoot,← Polynomial.coeff_zero_eq_eval_zero]
      exact hz
    have hbad := hNo 0 hroot
    simp only [norm_zero] at hbad
    have hnonneg : 0 ≤ 2*(d:ℝ) := by positivity
    linarith
  have hD : D≠0 := by
    intro hz
    apply hD0
    simp [hz]
  have hDdeg : D.natDegree=d := iterate_derivative_natDegree p hp l d hDegree
  obtain ⟨b,hb,hFactorD⟩ : ∃ b : Fin d → ℂ,
      (∀ i, D.IsRoot (b i) ∧ b i≠0) ∧
      D=Polynomial.C (D.coeff 0)*∏ i, (1-Polynomial.C ((b i)⁻¹)*Polynomial.X) := by
    rw [← hDdeg]
    exact exists_normalized_root_factorization D hD hD0
  have hInv : ∀ i, ‖(b i)⁻¹‖ ≤ 1/(2*(d:ℝ)) := by
    intro i
    exact reciprocal_root_norm_le (b i) (2*(d:ℝ)) (by positivity)
      (le_of_lt (hNo (b i) (hb i).1))
  exact local_derivative_exclusion_impossible l d hd p s a hFactor hDegree
    (selected_factor_quotient_degree l d hd p s hp a hFactor hDegree) ha hD0
    (fun i => (b i)⁻¹) hInv (normalized_factor_to_series D d b hFactorD)

theorem unit_disk_capture_of_selected_divisibility (l d : ℕ) (hd : 0 < d)
    (p : Polynomial ℂ) (hp : p≠0) (a : Fin (l+1) → ℂ)
    (hDvd : (∏ i, (Polynomial.X-Polynomial.C (a i))) ∣ p)
    (hDegree : p.natDegree=l+d) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧ ‖z‖ ≤ 2*(d:ℝ) := by
  obtain ⟨s,hs⟩ := hDvd
  exact unit_disk_capture_from_selected_factors l d hd p s hp a hs hDegree ha

end NLADerivativeLocalCaptureUnit
end
