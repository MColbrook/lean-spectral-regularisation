module

public import SpectralRegularisation.Implementation.DerivativeCommonCentreGeometryWork
public import SpectralRegularisation.Implementation.DerivativeLocalCaptureDiskWork
public import SpectralRegularisation.Implementation.DerivativeSelectedFactorsWork
public import SpectralRegularisation.Implementation.PolynomialRootEnumerationWork
public import Mathlib.Tactic

@[expose] public section

/-! AI source common derivative centre. The common root is derived from
actual local capture and an actual constructed least disk. Root lists below
are mathematical multiplicity witnesses; no runtime root oracle is supplied. -/
noncomputable section
namespace NLADerivativeCommonCentre
open scoped BigOperators
open NLADerivativeCommonCentreGeometry NLADerivativeLocalCaptureDisk
  NLADerivativeSelectedFactors NLAPolynomialRootEnumeration

theorem common_centre_for_factored_polynomial (p : Polynomial ℂ) (hp : p≠0)
    (m l : ℕ) (hDegree : p.natDegree=m) (hHalf : m ≤ 2*l) (hlt : l<m)
    (a : Fin m → ℂ)
    (hFactor : p=Polynomial.C p.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C (a i))) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧
      ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m), l+1 ≤ S.card →
        (∀ i ∈ S, ‖a i-c‖ ≤ R) → ‖z-c‖ ≤ (2*((m-l:ℕ):ℝ)+2)*R := by
  have hd : 0 < m-l := by omega
  have hDegree' : p.natDegree=l+(m-l) := by omega
  have hLocal : ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m),
      0 ≤ R → S.card=l+1 → (∀ i ∈ S, dist (a i) c ≤ R) →
      ∃ z ∈ {z : ℂ | ((Polynomial.derivative)^[l] p).IsRoot z},
        dist z c ≤ 2*((m-l:ℕ):ℝ)*R := by
    intro c R S hR hS hCover
    obtain ⟨b,hb,hDvd⟩ := selected_divisor_enumeration p p.leadingCoeff a hFactor S (l+1) hS
    have hbCover : ∀ j, ‖b j-c‖ ≤ R := by
      intro j
      obtain ⟨i,hi,hbi⟩ := hb j
      rw [hbi]
      simpa only [dist_eq_norm] using hCover i hi
    obtain ⟨z,hz,hzc⟩ := disk_capture_of_selected_divisibility l (m-l) hd p hp b hDvd hDegree' c R hR hbCover
    exact ⟨z,hz,by simpa only [dist_eq_norm] using hzc⟩
  obtain ⟨z,hz,hAll⟩ := source_common_point_of_local_capture a hHalf hlt
    {z : ℂ | ((Polynomial.derivative)^[l] p).IsRoot z} hLocal
  refine ⟨z,hz,?_⟩
  intro c R S hS hCover
  have hCover' : ∀ i ∈ S, dist (a i) c ≤ R := by simpa only [dist_eq_norm] using hCover
  simpa only [dist_eq_norm] using hAll c R S hS hCover'

theorem common_derivative_centre_witness (p : Polynomial ℂ) (hp : p≠0) (l : ℕ)
    (hHalf : p.natDegree ≤ 2*l) (hlt : l<p.natDegree) :
    ∃ a : Fin p.natDegree → ℂ,
      (∀ i, p.IsRoot (a i)) ∧
      p=Polynomial.C p.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C (a i)) ∧
      ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧
        ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin p.natDegree), l+1 ≤ S.card →
          (∀ i ∈ S, ‖a i-c‖ ≤ R) → ‖z-c‖ ≤ (2*((p.natDegree-l:ℕ):ℝ)+2)*R := by
  obtain ⟨a,ha,hFactor⟩ := exists_root_enumeration p hp
  exact ⟨a,ha,hFactor,common_centre_for_factored_polynomial p hp p.natDegree l rfl hHalf hlt a hFactor⟩

end NLADerivativeCommonCentre
end
