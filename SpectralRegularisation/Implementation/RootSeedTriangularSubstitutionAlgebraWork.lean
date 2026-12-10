module

public import SpectralRegularisation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Algebra for the actual descending triangular-substitution loop.
The loop will prove the final recurrence and unit upper-triangular shape;
these lemmas derive its matrix eigenvector equation and inverse identities.
Mathlib's triangular determinant and nonsingular inverse are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularSubstitutionAlgebra
open Matrix DeterministicSpectralRegularisation
open scoped BigOperators

theorem upper_product_entry {n : ℕ} (T S : CMatrix n) (hT : T.IsUpperTriangular) (i j : Fin n) :
    (T*S) i j=T i i*S i j+∑ k : Fin n,if i<k then T i k*S k j else 0 := by
  rw [Matrix.mul_apply]
  have hTerm (k : Fin n) : T i k*S k j=
      (if k=i then T i i*S i j else 0)+(if i<k then T i k*S k j else 0) := by
    by_cases hki : k=i
    · subst k
      simp
    · by_cases hik : i<k
      · simp [hki,hik]
      · have hlt : k < i := lt_of_le_of_ne (le_of_not_gt hik) hki
        have hz : T i k=0 := hT hlt
        simp [hki,hik,hz]
  calc
    (∑ k : Fin n,T i k*S k j)=∑ k : Fin n,
        ((if k=i then T i i*S i j else 0)+(if i<k then T i k*S k j else 0)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hTerm k
    _=T i i*S i j+∑ k : Fin n,if i<k then T i k*S k j else 0 := by
      rw [Finset.sum_add_distrib]
      simp

theorem upper_tail_zero {n : ℕ} (T S : CMatrix n) (hS : S.IsUpperTriangular)
    (i j : Fin n) (hji : j ≤ i) :
    (∑ k : Fin n,if i<k then T i k*S k j else 0)=0 := by
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hik : i<k
  · have hz : S k j=0 := hS (lt_of_le_of_lt hji hik)
    simp [hik,hz]
  · simp [hik]

theorem substitution_mul {n : ℕ} (T S : CMatrix n) (values : Fin n → ℂ)
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hValues : ∀ i,values i=T i i)
    (hRecurrence : ∀ i j : Fin n,i<j →
      (values j-T i i)*S i j=∑ k : Fin n,if i<k then T i k*S k j else 0) :
    T*S=S*Matrix.diagonal values := by
  ext i j : 1
  rw [upper_product_entry T S hT i j,Matrix.mul_diagonal]
  rcases lt_trichotomy i j with hij|hij|hji
  · rw [←hRecurrence i j hij]
    ring
  · subst j
    rw [upper_tail_zero T S hS i i le_rfl,hOne i,hValues i]
    ring
  · rw [upper_tail_zero T S hS i j hji.le,hS hji]
    ring

theorem substitution_det {n : ℕ} (S : CMatrix n) (hS : S.IsUpperTriangular)
    (hOne : ∀ i,S i i=1) : S.det=1 := by
  rw [Matrix.det_of_isUpperTriangular hS]
  simp [hOne]

theorem substitution_isUnit {n : ℕ} (S : CMatrix n) (hS : S.IsUpperTriangular)
    (hOne : ∀ i,S i i=1) : IsUnit S := by
  apply (Matrix.isUnit_iff_isUnit_det S).mpr
  rw [substitution_det S hS hOne]
  exact isUnit_one

theorem substitution_inverse {n : ℕ} (S : CMatrix n) (hS : S.IsUpperTriangular)
    (hOne : ∀ i,S i i=1) : S*S⁻¹=1 ∧ S⁻¹*S=1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp (substitution_isUnit S hS hOne)
  exact ⟨Matrix.mul_nonsing_inv S hd,Matrix.nonsing_inv_mul S hd⟩

theorem substitution_diagonalization {n : ℕ} (T S : CMatrix n) (values : Fin n → ℂ)
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hValues : ∀ i,values i=T i i)
    (hRecurrence : ∀ i j : Fin n,i<j →
      (values j-T i i)*S i j=∑ k : Fin n,if i<k then T i k*S k j else 0) :
    S*S⁻¹=1 ∧ S⁻¹*S=1 ∧ T=S*Matrix.diagonal values*S⁻¹ := by
  obtain ⟨hRight,hLeft⟩ := substitution_inverse S hS hOne
  refine ⟨hRight,hLeft,?_⟩
  calc
    T=T*(S*S⁻¹) := by rw [hRight,mul_one]
    _=(T*S)*S⁻¹ := (mul_assoc _ _ _).symm
    _=(S*Matrix.diagonal values)*S⁻¹ := by rw [substitution_mul T S values hT hS hOne hValues hRecurrence]

end NLARootSeedTriangularSubstitutionAlgebra
end
