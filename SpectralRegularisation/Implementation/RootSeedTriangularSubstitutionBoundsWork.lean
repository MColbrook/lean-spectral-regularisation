module

public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionAlgebraWork
public import SpectralRegularisation.Implementation.RootSeedKrylovBoundsWork

@[expose] public section

/-! Quantitative bounds for the actual triangular-substitution recurrence.
Backward induction bounds all entries, then existing attributed Euclidean
entry/operator and cofactor estimates bound the explicit inverse. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularSubstitutionBounds
open Matrix DeterministicSpectralRegularisation NLARootSeedTriangularSubstitutionAlgebra
  NLARootSeedKrylovBounds NLAResolventCofactorCaps
open scoped BigOperators Matrix.Norms.L2Operator

def growth (n : ℕ) (M d : ℝ) : ℝ := 1+(n:ℝ)*M/d
def scale (n : ℕ) (M d : ℝ) : ℝ := ((n:ℝ)+1)*(growth n M d)^n

theorem growth_ge_one (n : ℕ) (M d : ℝ) (hM : 0 ≤ M) (hd : 0 < d) :
    1 ≤ growth n M d := by
  have h : 0 ≤ (n:ℝ)*M/d := div_nonneg (mul_nonneg (Nat.cast_nonneg n) hM) hd.le
  unfold growth
  linarith

theorem growth_weight (n : ℕ) (M d : ℝ) (hd : 0 < d) : (n:ℝ)*M ≤ d*growth n M d := by
  have he : d*growth n M d=d+(n:ℝ)*M := by
    unfold growth
    field_simp [ne_of_gt hd]
  rw [he]
  linarith

theorem entry_bound {n : ℕ} (T S : CMatrix n) (values : Fin n → ℂ) (M d : ℝ)
    (hM : 0 ≤ M) (hd : 0 < d) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hEntry : ∀ i k,‖T i k‖ ≤ M)
    (hGap : ∀ i j : Fin n,i < j → d ≤ ‖values j-T i i‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    ∀ i j,‖S i j‖ ≤ (growth n M d)^n := by
  let R := growth n M d
  have hR : 1 ≤ R := growth_ge_one n M d hM hd
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hWeight : (n:ℝ)*M ≤ d*R := growth_weight n M d hd
  have hBound : ∀ depth : ℕ,∀ i : Fin n,n-i.val=depth → ∀ j,‖S i j‖ ≤ R^depth := by
    intro depth
    induction depth using Nat.strong_induction_on with
    | h depth ih =>
      intro i hi j
      have hDepth : 0 < depth := by have h := i.isLt; omega
      by_cases hij : i < j
      · have hEach (k : Fin n) : ‖(if i < k then T i k*S k j else 0 : ℂ)‖ ≤ M*R^(depth-1) := by
          by_cases hik : i < k
          · rw [if_pos hik,norm_mul]
            have hkDepth : n-k.val < depth := by have h := k.isLt; omega
            have hSmall := ih (n-k.val) hkDepth k rfl j
            have hExp : n-k.val ≤ depth-1 := by omega
            have hPower : ‖S k j‖ ≤ R^(depth-1) :=
              hSmall.trans (pow_le_pow_right₀ hR hExp)
            exact mul_le_mul (hEntry i k) hPower (norm_nonneg _) hM
          · rw [if_neg hik,norm_zero]
            exact mul_nonneg hM (pow_nonneg hR0 _)
        have hSum : ‖∑ k : Fin n,if i < k then T i k*S k j else 0‖ ≤ (n:ℝ)*M*R^(depth-1) := by
          calc
            _ ≤ ∑ k : Fin n,‖(if i < k then T i k*S k j else 0 : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _k : Fin n,M*R^(depth-1) := Finset.sum_le_sum (fun k _ => hEach k)
            _=(n:ℝ)*M*R^(depth-1) := by simp [nsmul_eq_mul,mul_assoc]
        have hNorm := congrArg norm (hRecurrence i j hij)
        rw [norm_mul] at hNorm
        have hLower : d*‖S i j‖ ≤ (n:ℝ)*M*R^(depth-1) :=
          ((mul_le_mul_of_nonneg_right (hGap i j hij) (norm_nonneg _)).trans (le_of_eq hNorm)).trans hSum
        have hPow : R^depth=R^(depth-1)*R := by
          calc
            R^depth=R^(depth-1+1) := by rw [show depth-1+1=depth by omega]
            _=R^(depth-1)*R := pow_succ _ _
        have hUpper : d*‖S i j‖ ≤ d*R^depth := hLower.trans (by
          calc
            (n:ℝ)*M*R^(depth-1) ≤ (d*R)*R^(depth-1) :=
              mul_le_mul_of_nonneg_right hWeight (pow_nonneg hR0 _)
            _=d*R^depth := by rw [hPow]; ring)
        exact (mul_le_mul_iff_right₀ hd).mp (by simpa only [mul_comm d] using hUpper)
      · by_cases heq : i=j
        · subst j
          rw [hOne i,norm_one]
          exact one_le_pow₀ hR
        · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm heq)
          rw [hS hji,norm_zero]
          exact pow_nonneg hR0 _
  intro i j
  exact (hBound (n-i.val) i rfl j).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))

theorem operator_bound {n : ℕ} (T S : CMatrix n) (values : Fin n → ℂ) (M d : ℝ)
    (hM : 0 ≤ M) (hd : 0 < d) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hEntry : ∀ i k,‖T i k‖ ≤ M)
    (hGap : ∀ i j : Fin n,i < j → d ≤ ‖values j-T i i‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    ‖S‖ ≤ scale n M d := by
  have hR := growth_ge_one n M d hM hd
  have hPower : 0 ≤ (growth n M d)^n := pow_nonneg (zero_le_one.trans hR) _
  calc
    ‖S‖ ≤ (n:ℝ)*(growth n M d)^n :=
      operatorNorm_le_card_mul_entry_bound S _ hPower (entry_bound T S values M d hM hd hS hOne hEntry hGap hRecurrence)
    _ ≤ scale n M d := mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ (n:ℝ)+1) hPower

theorem scale_ge_one (n : ℕ) (M d : ℝ) (hM : 0 ≤ M) (hd : 0 < d) : 1 ≤ scale n M d := by
  have hp : 1 ≤ (growth n M d)^n := one_le_pow₀ (growth_ge_one n M d hM hd)
  have he := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (zero_le_one.trans hp)
  unfold scale
  nlinarith only [hp,he]

theorem dimension_le_scale (n : ℕ) (M d : ℝ) (hM : 0 ≤ M) (hd : 0 < d) :
    (n:ℝ) ≤ scale n M d := by
  have hp : 1 ≤ (growth n M d)^n := one_le_pow₀ (growth_ge_one n M d hM hd)
  have h := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
  unfold scale
  nlinarith only [h]

theorem inverse_and_condition_bound {n : ℕ} (T S : CMatrix n) (values : Fin n → ℂ) (M d : ℝ)
    (hM : 0 ≤ M) (hd : 0 < d) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hEntry : ∀ i k,‖T i k‖ ≤ M)
    (hGap : ∀ i j : Fin n,i < j → d ≤ ‖values j-T i i‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    ‖S‖ ≤ scale n M d ∧ ‖S⁻¹‖ ≤ (scale n M d)^(4*n) ∧
      ‖S‖*‖S⁻¹‖ ≤ (scale n M d)^(4*n+1) := by
  have hScale := scale_ge_one n M d hM hd
  have hNorm := operator_bound T S values M d hM hd hS hOne hEntry hGap hRecurrence
  have hCube : ‖S‖ ≤ (scale n M d)^3 := hNorm.trans (by
    calc
      scale n M d=(scale n M d)^1 := (pow_one _).symm
      _ ≤ (scale n M d)^3 := pow_le_pow_right₀ hScale (by decide))
  have hInv := inverse_norm_le S (scale n M d) 1 hScale (dimension_le_scale n M d hM hd)
    hCube (by norm_num) (by rw [substitution_det S hS hOne,norm_one])
  simp only [div_one] at hInv
  refine ⟨hNorm,hInv,?_⟩
  calc
    ‖S‖*‖S⁻¹‖ ≤ scale n M d*(scale n M d)^(4*n) :=
      mul_le_mul hNorm hInv (norm_nonneg _) (zero_le_one.trans hScale)
    _=(scale n M d)^(4*n+1) := by rw [pow_succ]; ring

end NLARootSeedTriangularSubstitutionBounds
end
