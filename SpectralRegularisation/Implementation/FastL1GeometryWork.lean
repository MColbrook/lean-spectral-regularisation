module

public import SpectralRegularisation.Implementation.FastL1DefinitionsWork

@[expose] public section

/-! Exact two-dimensional l1/Euclidean inequalities. Square roots occur
only in proved bounds; the forthcoming ordinary code uses field steps
and comparisons. All arithmetic is kernel checked. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Geometry
open NLAPolynomialDegree

def l1 (z : ℂ) : ℝ := |z.re|+|z.im|

theorem l1_nonnegative (z : ℂ) : 0 ≤ l1 z:=add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem l1_neg (z : ℂ) : l1 (-z)=l1 z := by simp [l1]

theorem l1_add_le (z w : ℂ) : l1 (z+w) ≤ l1 z+l1 w := by
  have h:=add_le_add (abs_add_le z.re w.re) (abs_add_le z.im w.im)
  simp only [l1,Complex.add_re,Complex.add_im]
  linarith only [h]

theorem normSq_le_l1_sq (z : ℂ) : Complex.normSq z ≤ (l1 z)^2 := by
  simp only [Complex.normSq_apply,l1]
  nlinarith only [sq_abs z.re,sq_abs z.im,mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]

theorem l1_sq_le_two_normSq (z : ℂ) : (l1 z)^2 ≤ 2*Complex.normSq z := by
  simp only [Complex.normSq_apply,l1]
  nlinarith only [sq_abs z.re,sq_abs z.im,sq_nonneg (|z.re|-|z.im|)]

theorem l1_le_sqrt_two_norm (z : ℂ) : l1 z ≤ Real.sqrt 2*‖z‖ := by
  have hSq:=l1_sq_le_two_normSq z
  have hTarget : (Real.sqrt 2*‖z‖)^2=2*Complex.normSq z := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm]
  have hNonnegative : 0 ≤ Real.sqrt 2*‖z‖:=mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith only [hSq,hTarget,l1_nonnegative z,hNonnegative]

theorem distance_eq_l1 (memory : ℕ → ℝ) (nodes i j : ℕ) :
    NLAFastL1Nearest.distance memory nodes i j=l1 (readComplex memory nodes i-readComplex memory nodes j) := rfl

theorem four_point_le (a b c d : ℂ) : l1 (a-b) ≤ l1 (c-d)+l1 (a-c)+l1 (b-d) := by
  have hA:=l1_add_le (a-c) ((c-d)+(d-b))
  have hB:=l1_add_le (c-d) (d-b)
  have hEq : (a-c)+((c-d)+(d-b))=a-b:=by ring
  have hNeg : d-b=-(b-d):=by ring
  rw [hEq] at hA
  rw [hNeg] at hA hB
  rw [l1_neg] at hB
  linarith only [hA,hB]

theorem pair_perturbation (a b c d : ℂ) (e : ℝ)
    (hA : ‖a-c‖ ≤ e) (hB : ‖b-d‖ ≤ e) :
    |l1 (a-b)-l1 (c-d)| ≤ 2*Real.sqrt 2*e := by
  have hAc : l1 (a-c) ≤ Real.sqrt 2*e:=
    (l1_le_sqrt_two_norm _).trans (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
  have hBd : l1 (b-d) ≤ Real.sqrt 2*e:=
    (l1_le_sqrt_two_norm _).trans (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _))
  have hCA : l1 (c-a)=l1 (a-c) := by rw [show c-a=-(a-c) by ring,l1_neg]
  have hDB : l1 (d-b)=l1 (b-d) := by rw [show d-b=-(b-d) by ring,l1_neg]
  have hForward:=four_point_le a b c d
  have hBackward:=four_point_le c d a b
  rw [hCA,hDB] at hBackward
  exact abs_le.mpr ⟨by linarith only [hBackward,hAc,hBd],by linarith only [hForward,hAc,hBd]⟩

end NLAFastL1Geometry
end
