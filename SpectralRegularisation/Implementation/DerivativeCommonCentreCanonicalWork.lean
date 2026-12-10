module

public import SpectralRegularisation.Implementation.DerivativeCommonCentreCountsWork
public import SpectralRegularisation.Implementation.PolynomialRootOccurrenceFactorWork
public import Mathlib.Tactic

@[expose] public section

/-! AI source common derivative centre with canonical multiplicity counting.
The endpoint receives only the polynomial and derivative-order domain guards.
No root enumeration, local capture, minimizing disk or factor witness is input. -/
noncomputable section
namespace NLADerivativeCommonCentreCanonical
open scoped BigOperators
open NLADerivativeCommonCentreCounts NLAPolynomialRootOccurrenceFactor

/-- Mathematical number of actual root occurrences in a closed disk; not a
claimed RAM primitive or an executed root-enumeration routine. -/
noncomputable def rootDiskCount (F : Polynomial ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  Nat.card {r : F.roots // ‖(r:ℂ)-c‖ ≤ R}

theorem rootDiskCount_eq_enum_count (F : Polynomial ℂ) (e : Fin F.natDegree ≃ F.roots)
    (c : ℂ) (R : ℝ) : rootDiskCount F c R=
      Nat.card {i : Fin F.natDegree // ‖((e i : F.roots):ℂ)-c‖ ≤ R} := by
  let E : {i : Fin F.natDegree // ‖((e i : F.roots):ℂ)-c‖ ≤ R} ≃
      {r : F.roots // ‖(r:ℂ)-c‖ ≤ R} := {
    toFun := fun i => ⟨e i.val,i.property⟩
    invFun := fun r => ⟨e.symm r.val,by simpa using r.property⟩
    left_inv := by intro i; apply Subtype.ext; exact e.symm_apply_apply i.val
    right_inv := by intro r; apply Subtype.ext; exact e.apply_symm_apply r.val }
  exact (Nat.card_congr E).symm

theorem common_derivative_centre (F : Polynomial ℂ) (l : ℕ)
    (hHalf : F.natDegree ≤ 2*l) (hlt : l<F.natDegree) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] F).IsRoot z ∧
      ∀ c : ℂ, ∀ R : ℝ, l+1 ≤ rootDiskCount F c R →
        ‖z-c‖ ≤ (2*((F.natDegree-l:ℕ):ℝ)+2)*R := by
  classical
  have hF : F≠0 := by intro hz; simpa [hz] using hlt
  obtain ⟨e,hFactor⟩ := exists_root_occurrence_factorization F
  let a : Fin F.natDegree → ℂ := fun i => ((e i : F.roots):ℂ)
  obtain ⟨z,hz,hAll⟩ := common_centre_for_factored_counts F hF F.natDegree l rfl hHalf hlt a hFactor
  refine ⟨z,hz,?_⟩
  intro c R hCount
  rw [rootDiskCount_eq_enum_count F e c R] at hCount
  exact hAll c R hCount

theorem source_common_derivative_centre (F : Polynomial ℂ) (m l : ℕ)
    (hDegree : F.natDegree=m) (hHalf : m ≤ 2*l) (hlt : l<m) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] F).IsRoot z ∧
      ∀ c : ℂ, ∀ R : ℝ, l+1 ≤ rootDiskCount F c R →
        ‖z-c‖ ≤ (2*((m-l:ℕ):ℝ)+2)*R := by
  simpa only [hDegree] using common_derivative_centre F l (by omega) (by omega)

end NLADerivativeCommonCentreCanonical
end
