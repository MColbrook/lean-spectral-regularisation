module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionsWork

@[expose] public section

/-! Field-only positive scales for the initial old-pole perturbation.
The actual squared Frobenius sums require no square-root instruction.
The accepted finite Cauchy--Schwarz row bound is reused with attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleFrobenius
open DeterministicSpectralRegularisation Matrix WithLp NLARootOldPoleDirections
open scoped BigOperators

def fieldScale {n : ℕ} (A : CMatrix n) : ℝ :=
  ((n:ℝ)*(1+frobeniusSquared A))⁻¹

theorem field_scale_positive {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n) : 0 < fieldScale A := by
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hF := frobeniusSquared_nonneg A
  unfold fieldScale
  positivity

theorem frobenius_adjoint {n : ℕ} (A : CMatrix n) :
    frobeniusSquared Aᴴ=frobeniusSquared A := by
  simp only [frobeniusSquared,Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem field_scale_adjoint {n : ℕ} (A : CMatrix n) : fieldScale Aᴴ=fieldScale A := by
  simp only [fieldScale,frobenius_adjoint]

theorem ones_square_bound {n : ℕ} (A : CMatrix n) :
    ‖(toLp 2 (A.mulVec (fun _ => 1)) : EuclideanSpace ℂ (Fin n))‖^2 ≤
      (n:ℝ)*frobeniusSquared A := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i : Fin n,(∑ j : Fin n,‖A i j‖^2)*(n:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [Matrix.mulVec,dotProduct] using mulVec_row_square_bound A (fun _=>1) i
    _=(n:ℝ)*frobeniusSquared A := by
      rw [←Finset.sum_mul]
      unfold frobeniusSquared
      ring

theorem right_square_bound {n : ℕ} (A : CMatrix n) (a : ℝ) :
    ‖(toLp 2 (rightDirection A a) : EuclideanSpace ℂ (Fin n))‖^2 ≤
      a^2*((n:ℝ)*frobeniusSquared A) := by
  have hScale : ‖(toLp 2 (rightDirection A a) : EuclideanSpace ℂ (Fin n))‖^2=
      a^2*‖(toLp 2 (A.mulVec (fun _=>1)) : EuclideanSpace ℂ (Fin n))‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [rightDirection,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  rw [hScale]
  exact mul_le_mul_of_nonneg_left (ones_square_bound A) (sq_nonneg a)

theorem field_scale_square_bound {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n) :
    (fieldScale A)^2*((n:ℝ)*frobeniusSquared A) ≤ 1 := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hF := frobeniusSquared_nonneg A
  have hN2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hN]
  have hF2 : frobeniusSquared A ≤ (1+frobeniusSquared A)^2 := by
    nlinarith only [hF,sq_nonneg (frobeniusSquared A)]
  have hD2 : (n:ℝ)*frobeniusSquared A ≤ ((n:ℝ)*(1+frobeniusSquared A))^2 := by
    rw [mul_pow]
    exact mul_le_mul hN2 hF2 hF (sq_nonneg _)
  have hN0 : (0:ℝ) < (n:ℝ) := lt_of_lt_of_le zero_lt_one hN
  have hD : (n:ℝ)*(1+frobeniusSquared A)≠0 := ne_of_gt (mul_pos hN0 (by linarith only [hF]))
  have hOne : (fieldScale A)^2*((n:ℝ)*(1+frobeniusSquared A))^2=1 := by
    rw [←mul_pow]
    simp only [fieldScale,inv_mul_cancel₀ hD,one_pow]
  exact (mul_le_mul_of_nonneg_left hD2 (sq_nonneg (fieldScale A))).trans_eq hOne

theorem right_norm_le_one {n : ℕ} (hn : 1 ≤ n) (X : CMatrix n) :
    ‖(toLp 2 (rightDirection X (fieldScale X)) : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := by
  have h := (right_square_bound X (fieldScale X)).trans (field_scale_square_bound hn X)
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using h)

theorem left_norm_le_one {n : ℕ} (hn : 1 ≤ n) (W : CMatrix n) :
    ‖(toLp 2 (leftDirection W (fieldScale W)) : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := by
  have h := right_norm_le_one hn Wᴴ
  rw [field_scale_adjoint] at h
  exact h

end NLARootOldPoleFrobenius
end
