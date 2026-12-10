module

public import SpectralRegularisation.Implementation.DerivativeCommonCentreWork
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! AI closed-disk occurrence counts in an arbitrary exact root factorization. -/
noncomputable section
namespace NLADerivativeCommonCentreCounts
open scoped BigOperators
open NLADerivativeCommonCentre

theorem common_centre_for_factored_counts (p : Polynomial ℂ) (hp : p≠0)
    (m l : ℕ) (hDegree : p.natDegree=m) (hHalf : m ≤ 2*l) (hlt : l<m)
    (a : Fin m → ℂ)
    (hFactor : p=Polynomial.C p.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C (a i))) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧
      ∀ c : ℂ, ∀ R : ℝ, l+1 ≤ Nat.card {i : Fin m // ‖a i-c‖ ≤ R} →
        ‖z-c‖ ≤ (2*((m-l:ℕ):ℝ)+2)*R := by
  classical
  obtain ⟨z,hz,hAll⟩ := common_centre_for_factored_polynomial p hp m l hDegree hHalf hlt a hFactor
  refine ⟨z,hz,?_⟩
  intro c R hCount
  let S := Finset.univ.filter (fun i : Fin m => ‖a i-c‖ ≤ R)
  have hS : l+1 ≤ S.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hCount
  have hCover : ∀ i ∈ S, ‖a i-c‖ ≤ R := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  exact hAll c R S hS hCover

end NLADerivativeCommonCentreCounts
end
