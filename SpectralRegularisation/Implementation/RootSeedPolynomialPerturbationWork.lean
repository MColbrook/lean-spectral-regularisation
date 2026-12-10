module

public import SpectralRegularisation

@[expose] public section

/-! Exact coefficient bounds for perturbing a list of roots.
The coefficient recurrence reuses pinned Mathlib polynomial identities. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPolynomialPerturbation
open Polynomial

def linearProduct (zs : List ℂ) : ℂ[X] := (zs.map (fun z=>X-C z)).prod

theorem linearProduct_cons (z : ℂ) (zs : List ℂ) :
    linearProduct (z::zs)=(X-C z)*linearProduct zs := rfl

theorem linearProduct_coefficient_bound (R : ℝ) (hR : 0 ≤ R) (zs : List ℂ) :
    (∀z ∈ zs,‖z‖ ≤ R) → ∀j : ℕ,
      ‖(linearProduct zs).coeff j‖ ≤ (1+R)^zs.length := by
  induction zs with
  | nil =>
    intro hz j
    cases j <;> simp [linearProduct,Polynomial.coeff_one]
  | cons z zs ih =>
    intro hz j
    have hzn : ‖z‖ ≤ R := hz z (by simp)
    have hzs : ∀w ∈ zs,‖w‖ ≤ R := fun w hw=>hz w (by simp [hw])
    have hi:=ih hzs
    rw [linearProduct_cons,sub_mul]
    simp only [List.length_cons,pow_succ]
    cases j with
    | zero =>
      simp only [coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg,norm_mul]
      calc
        _ ≤ R*(1+R)^zs.length := mul_le_mul hzn (hi 0) (norm_nonneg _) hR
        _ ≤ (1+R)^zs.length*(1+R) := by
          nlinarith [pow_nonneg (by linarith : 0 ≤ 1+R) zs.length]
    | succ j =>
      simp only [coeff_sub,coeff_X_mul,coeff_C_mul]
      calc
        _ ≤ ‖(linearProduct zs).coeff j‖+‖z‖*‖(linearProduct zs).coeff (j+1)‖ := by
          simpa only [norm_mul] using norm_sub_le
            ((linearProduct zs).coeff j) (z*(linearProduct zs).coeff (j+1))
        _ ≤ (1+R)^zs.length+R*(1+R)^zs.length :=
          add_le_add (hi j) (mul_le_mul hzn (hi (j+1)) (norm_nonneg _) hR)
        _ = (1+R)^zs.length*(1+R) := by ring

theorem linear_factor_coefficient_bound (p : ℂ[X]) (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀j,‖p.coeff j‖ ≤ D) (z : ℂ) (hz : ‖z‖ ≤ 3) (j : ℕ) :
    ‖((X-C z)*p).coeff j‖ ≤ 4*D := by
  rw [sub_mul]
  cases j with
  | zero =>
    simp only [coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg,norm_mul]
    have hh:=mul_le_mul hz (hp 0) (norm_nonneg (p.coeff 0)) (by norm_num : (0:ℝ) ≤ 3)
    linarith
  | succ j =>
    simp only [coeff_sub,coeff_X_mul,coeff_C_mul]
    have hh:=norm_sub_le (p.coeff j) (z*p.coeff (j+1))
    rw [norm_mul] at hh
    have hm:=mul_le_mul hz (hp (j+1)) (norm_nonneg (p.coeff (j+1))) (by norm_num : (0:ℝ) ≤ 3)
    linarith [hp j]

end NLARootSeedPolynomialPerturbation
end
