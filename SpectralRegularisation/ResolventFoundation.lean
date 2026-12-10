/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license; see LICENSE.
AI-assisted development by OpenAI Codex. See formalization.yaml.
-/
module

public import SpectralRegularisation.CoveringFoundation

@[expose] public section

/-! Actual Frobenius correction and structured displacement, Gram, Cauchy and Schur algebra with explicit remaining accuracy and certificate premises. -/

noncomputable section

namespace NLAStructuredCorrection

open Matrix WithLp DeterministicSpectralRegularisation
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

/-- A scalar sum for rectangular matrices, with no change of matrix norm instance. -/
def rectFrobeniusSquared {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem rectFrobeniusSquared_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    0 ≤ rectFrobeniusSquared A := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem rectFrobeniusSquared_square {n : ℕ} (A : CMatrix n) :
    rectFrobeniusSquared A = frobeniusSquared A := rfl

theorem rectFrobeniusSquared_conjTranspose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    rectFrobeniusSquared Aᴴ = rectFrobeniusSquared A := by
  unfold rectFrobeniusSquared
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

/-- Mixed Frobenius/operator estimate, retaining the Euclidean operator norm. -/
theorem rectFrobeniusSquared_mul_left {n m l : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    rectFrobeniusSquared (A * B) ≤ ‖A‖ ^ 2 * rectFrobeniusSquared B := by
  have hColumn (j : Fin l) :
      (∑ i, ‖(A * B) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * (∑ k, ‖B k j‖ ^ 2) := by
    let v : EuclideanSpace ℂ (Fin m) := toLp 2 (fun k => B k j)
    have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A v) 2
    simpa [EuclideanSpace.norm_sq_eq, mul_pow, v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      using h
  calc
    rectFrobeniusSquared (A * B) = ∑ j, ∑ i, ‖(A * B) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ‖A‖ ^ 2 * (∑ k, ‖B k j‖ ^ 2) := Finset.sum_le_sum (fun j _ => hColumn j)
    _ = ‖A‖ ^ 2 * rectFrobeniusSquared B := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

theorem rectFrobeniusSquared_mul_right {n m l : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    rectFrobeniusSquared (A * B) ≤ rectFrobeniusSquared A * ‖B‖ ^ 2 := by
  calc
    rectFrobeniusSquared (A * B) = rectFrobeniusSquared (A * B)ᴴ :=
      (rectFrobeniusSquared_conjTranspose (A * B)).symm
    _ = rectFrobeniusSquared (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ ^ 2 * rectFrobeniusSquared Aᴴ := rectFrobeniusSquared_mul_left Bᴴ Aᴴ
    _ = rectFrobeniusSquared A * ‖B‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose, rectFrobeniusSquared_conjTranspose, mul_comm]

theorem rectFrobeniusSqrt_mul_right {n m l : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    Real.sqrt (rectFrobeniusSquared (A * B)) ≤ Real.sqrt (rectFrobeniusSquared A) * ‖B‖ := by
  have h := Real.sqrt_le_sqrt (rectFrobeniusSquared_mul_right A B)
  simpa only [Real.sqrt_mul (rectFrobeniusSquared_nonneg A), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg B)] using h

/-- Exact squared Frobenius norm as a complex Gram trace. -/
theorem rectFrobeniusSquared_eq_gram_trace {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    (rectFrobeniusSquared A : ℂ) = Matrix.trace (Aᴴ * A) := by
  unfold rectFrobeniusSquared Matrix.trace Matrix.diag
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- The thin-factor Gram identity used for the correction test in Proposition5.4. -/
theorem thin_frobenius_squared_gram {n k : ℕ} (U V : Matrix (Fin n) (Fin k) ℂ) :
    (rectFrobeniusSquared (U * Vᴴ) : ℂ) = Matrix.trace ((Uᴴ * U) * (Vᴴ * V)) := by
  rw [rectFrobeniusSquared_eq_gram_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    Matrix.trace ((V * Uᴴ) * (U * Vᴴ)) = Matrix.trace (V * ((Uᴴ * U) * Vᴴ)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((Uᴴ * U) * Vᴴ) * V) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Uᴴ * U) * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]


/-- Residual correction in Frobenius norm, with the inverse in operator norm. -/
theorem correction_frobenius_bound {n : ℕ} (B X Z W : CMatrix n) (ε M : ℝ)
    (hε : 0 ≤ ε) (hResidual : Real.sqrt (frobeniusSquared (X * Z - B * X)) ≤ ε)
    (hInverse : ‖W‖ ≤ M) :
    Real.sqrt (frobeniusSquared ((X * Z - B * X) * W)) ≤ ε * M := by
  have h := rectFrobeniusSqrt_mul_right (X * Z - B * X) W
  change Real.sqrt (frobeniusSquared ((X * Z - B * X) * W)) ≤
    Real.sqrt (frobeniusSquared (X * Z - B * X)) * ‖W‖ at h
  exact h.trans (mul_le_mul hResidual hInverse (norm_nonneg _) hε)

/-- The source factor-two inverse bound, with an inverse actually constructed
from the true basis and the half-unit perturbation margin. -/
theorem near_basis_has_inverse_with_two_bound {n : ℕ} (Xtrue V X : CMatrix n)
    (hTrueRight : Xtrue * V = 1) (hTrueLeft : V * Xtrue = 1)
    (hSmall : ‖V‖ * ‖X - Xtrue‖ ≤ 1 / 2) :
    ∃ W : CMatrix n, X * W = 1 ∧ W * X = 1 ∧ ‖W‖ ≤ 2 * ‖V‖ := by
  have hE : ‖V * (Xtrue - X)‖ < 1 := by
    calc
      ‖V * (Xtrue - X)‖ ≤ ‖V‖ * ‖Xtrue - X‖ := norm_mul_le _ _
      _ = ‖V‖ * ‖X - Xtrue‖ := by rw [norm_sub_rev]
      _ ≤ 1 / 2 := hSmall
      _ < 1 := by norm_num
  let u₀ : (CMatrix n)ˣ := ⟨Xtrue, V, hTrueRight, hTrueLeft⟩
  let u₁ : (CMatrix n)ˣ := Units.oneSub (V * (Xtrue - X)) hE
  let u : (CMatrix n)ˣ := u₀ * u₁
  have hu : (↑u : CMatrix n) = X := by
    change Xtrue * (1 - V * (Xtrue - X)) = X
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hTrueRight, one_mul]
    abel
  let W : CMatrix n := ↑(u⁻¹)
  have hRight : X * W = 1 := by
    rw [← hu]
    exact u.val_inv
  have hLeft : W * X = 1 := by
    rw [← hu]
    exact u.inv_val
  have hIdentity : W = V + V * (Xtrue - X) * W := by
    symm
    rw [mul_sub, sub_mul, hTrueLeft, one_mul, Matrix.mul_assoc, hRight, mul_one]
    abel
  have hFactor : ‖V‖ * ‖Xtrue - X‖ ≤ 1 / 2 := by simpa only [norm_sub_rev] using hSmall
  have hNorm : ‖W‖ ≤ ‖V‖ + (1 / 2) * ‖W‖ := by
    calc
      ‖W‖ = ‖V + V * (Xtrue - X) * W‖ := congrArg norm hIdentity
      _ ≤ ‖V‖ + ‖V * (Xtrue - X) * W‖ := norm_add_le _ _
      _ ≤ ‖V‖ + (‖V‖ * ‖Xtrue - X‖) * ‖W‖ := by
        have hMul := (norm_mul_le (V * (Xtrue - X)) W).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le V (Xtrue - X)) (norm_nonneg W))
        linarith
      _ ≤ ‖V‖ + (1 / 2) * ‖W‖ :=
        by nlinarith [mul_le_mul_of_nonneg_right hFactor (norm_nonneg W)]
  exact ⟨W, hRight, hLeft, by linarith⟩

theorem near_basis_inverse_from_frobenius_error {n : ℕ} (Xtrue V X : CMatrix n)
    (hTrueRight : Xtrue * V = 1) (hTrueLeft : V * Xtrue = 1) (M : ℝ) (hM : 0 ≤ M)
    (hV : ‖V‖ ≤ M) (hError : M * Real.sqrt (frobeniusSquared (X - Xtrue)) ≤ 1 / 2) :
    ∃ W : CMatrix n, X * W = 1 ∧ W * X = 1 ∧ ‖W‖ ≤ 2 * M := by
  have hSmall : ‖V‖ * ‖X - Xtrue‖ ≤ 1 / 2 :=
    (mul_le_mul hV (operatorNorm_le_frobeniusSqrt (X - Xtrue)) (norm_nonneg _) hM).trans hError
  obtain ⟨W, hRight, hLeft, hBound⟩ := near_basis_has_inverse_with_two_bound Xtrue V X hTrueRight hTrueLeft hSmall
  exact ⟨W, hRight, hLeft, hBound.trans (by gcongr)⟩

/-- Quantitative mathematical correction engine: Frobenius residual and basis
error budgets give the desired Frobenius correction and exact similarity.
No candidate inverse is a supplied witness. -/
theorem exists_frobenius_small_exact_correction {n : ℕ} (B Xtrue V X Z : CMatrix n)
    (hTrueRight : Xtrue * V = 1) (hTrueLeft : V * Xtrue = 1) (M η : ℝ)
    (hM : 0 < M) (hη : 0 ≤ η) (hV : ‖V‖ ≤ M)
    (hError : M * Real.sqrt (frobeniusSquared (X - Xtrue)) ≤ 1 / 2)
    (hResidual : Real.sqrt (frobeniusSquared (X * Z - B * X)) ≤ η / (2 * M)) :
    ∃ W Δ : CMatrix n, X * W = 1 ∧ W * X = 1 ∧
      Δ = (X * Z - B * X) * W ∧ Real.sqrt (frobeniusSquared Δ) ≤ η ∧
      B + Δ = X * Z * W ∧ (B + Δ) * X = X * Z := by
  obtain ⟨W, hRight, hLeft, hBound⟩ := near_basis_inverse_from_frobenius_error Xtrue V X
    hTrueRight hTrueLeft M hM.le hV hError
  refine ⟨W, (X * Z - B * X) * W, hRight, hLeft, rfl, ?_,
    correction_similarity B X Z W hRight, correction_exact B X Z W hLeft⟩
  have h := correction_frobenius_bound B X Z W (η / (2 * M)) (2 * M)
    (by positivity) hResidual hBound
  simpa only [div_mul_cancel₀ η (by positivity : 2 * M ≠ 0)] using h


/-- Same thin Gram formula when the second stored factor is a row matrix. -/
theorem thin_product_gram {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ)
    (K : Matrix (Fin k) (Fin n) ℂ) :
    (rectFrobeniusSquared (U * K) : ℂ) = Matrix.trace ((Uᴴ * U) * (K * Kᴴ)) := by
  simpa only [Matrix.conjTranspose_conjTranspose] using thin_frobenius_squared_gram U Kᴴ

theorem thin_product_gram_real {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ)
    (K : Matrix (Fin k) (Fin n) ℂ) :
    rectFrobeniusSquared (U * K) = (Matrix.trace ((Uᴴ * U) * (K * Kᴴ))).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (thin_product_gram U K)

/-- A field comparison of the small Gram trace is a squared Frobenius test;
no square-root oracle is part of this identity. -/
theorem thin_gram_squared_test {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℂ)
    (K : Matrix (Fin k) (Fin n) ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hTest : (Matrix.trace ((Uᴴ * U) * (K * Kᴴ))).re ≤ η ^ 2) :
    Real.sqrt (rectFrobeniusSquared (U * K)) ≤ η := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hη).mp
  rw [Real.sq_sqrt (rectFrobeniusSquared_nonneg _), thin_product_gram_real U K]
  exact hTest

/-- Exact candidate residual factors from the source displacement relation. -/
theorem coordinate_residual_factors {n r s : ℕ} (Λ Y Z : CMatrix n)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (Cgen : Matrix (Fin r) (Fin n) ℂ)
    (hDisp : Λ * Y - Y * Z = -(Q * Cgen)) :
    Y * Z - (Λ + Q * F * Sᴴ) * Y = Q * (Cgen - F * Sᴴ * Y) := by
  have hYZ : Y * Z = Λ * Y + Q * Cgen := by
    calc
      Y * Z = Q * Cgen + (Λ * Y - Y * Z) + Y * Z := by rw [hDisp]; abel
      _ = Λ * Y + Q * Cgen := by abel
  rw [hYZ, Matrix.add_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

theorem original_residual_thin_factors {n r s : ℕ} (B X₀ W₀ Λ Y Z : CMatrix n)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (Cgen : Matrix (Fin r) (Fin n) ℂ)
    (hW₀X₀ : W₀ * X₀ = 1) (hB : B = X₀ * (Λ + Q * F * Sᴴ) * W₀)
    (hDisp : Λ * Y - Y * Z = -(Q * Cgen)) :
    (X₀ * Y) * Z - B * (X₀ * Y) = (X₀ * Q) * (Cgen - F * Sᴴ * Y) := by
  have hBX : B * (X₀ * Y) = X₀ * ((Λ + Q * F * Sᴴ) * Y) := by
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₀ X₀ Y, hW₀X₀, one_mul]
  calc
    (X₀ * Y) * Z - B * (X₀ * Y) = X₀ * (Y * Z - (Λ + Q * F * Sᴴ) * Y) := by
      rw [hBX, Matrix.mul_sub, Matrix.mul_assoc]
    _ = X₀ * (Q * (Cgen - F * Sᴴ * Y)) := by rw [coordinate_residual_factors Λ Y Z Q F S Cgen hDisp]
    _ = (X₀ * Q) * (Cgen - F * Sᴴ * Y) := by simp only [Matrix.mul_assoc]

theorem original_correction_thin_factors {n r s : ℕ} (B X₀ W₀ Λ Y Z W : CMatrix n)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (Cgen : Matrix (Fin r) (Fin n) ℂ)
    (hW₀X₀ : W₀ * X₀ = 1) (hB : B = X₀ * (Λ + Q * F * Sᴴ) * W₀)
    (hDisp : Λ * Y - Y * Z = -(Q * Cgen)) :
    ((X₀ * Y) * Z - B * (X₀ * Y)) * W =
      (X₀ * Q) * ((Cgen - F * Sᴴ * Y) * W) := by
  rw [original_residual_thin_factors B X₀ W₀ Λ Y Z Q F S Cgen hW₀X₀ hB hDisp, Matrix.mul_assoc]

/-- Exact three-term displacement identity after the auxiliary node change. -/
theorem auxiliary_node_displacement {n : ℕ} (Dₐ Dᵦ Λ Z H₁ Y H₂ : CMatrix n) :
    Dₐ * (H₁ * Y * H₂) - (H₁ * Y * H₂) * Dᵦ =
      (Dₐ * H₁ - H₁ * Λ) * Y * H₂ + H₁ * (Λ * Y - Y * Z) * H₂ +
        H₁ * Y * (Z * H₂ - H₂ * Dᵦ) := by
  noncomm_ring

/-- Exact inverse displacement with the same thin width. -/
theorem inverse_displacement_factors {n r : ℕ} (Λ Z Y W : CMatrix n)
    (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin r) (Fin n) ℂ)
    (hYW : Y * W = 1) (hWY : W * Y = 1) (hDisp : Λ * Y - Y * Z = U * V) :
    Z * W - W * Λ = -(W * U) * (V * W) := by
  have hTransform : W * (Λ * Y - Y * Z) * W = W * Λ - Z * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc W Y Z, hWY, one_mul]
    simp only [Matrix.mul_assoc, hYW, mul_one]
  have hFactor : W * Λ - Z * W = (W * U) * (V * W) := by
    rw [← hTransform, hDisp]
    simp only [Matrix.mul_assoc]
  calc
    Z * W - W * Λ = -(W * Λ - Z * W) := by abel
    _ = -((W * U) * (V * W)) := congrArg Neg.neg hFactor
    _ = -(W * U) * (V * W) := by rw [Matrix.neg_mul]

/-- The source Gram-inverse formula really is a two-sided inverse of Y. -/
theorem inverse_from_auxiliary_gram {n : ℕ} (H₁ Y H₂ A K H₂inv : CMatrix n)
    (hA : A = H₁ * Y * H₂) (hGram : K * (Aᴴ * A) = 1) (hH₂ : H₂ * H₂inv = 1) :
    (H₂ * K * Aᴴ * H₁) * Y = 1 ∧ Y * (H₂ * K * Aᴴ * H₁) = 1 := by
  have hMiddle : ((H₂ * K * Aᴴ * H₁) * Y) * H₂ = H₂ := by
    calc
      ((H₂ * K * Aᴴ * H₁) * Y) * H₂ = H₂ * (K * (Aᴴ * A)) := by
        rw [hA]
        simp only [Matrix.mul_assoc]
      _ = H₂ := by rw [hGram, mul_one]
  have hLeft : (H₂ * K * Aᴴ * H₁) * Y = 1 := by
    calc
      (H₂ * K * Aᴴ * H₁) * Y = ((H₂ * K * Aᴴ * H₁) * Y) * (H₂ * H₂inv) := by rw [hH₂, mul_one]
      _ = (((H₂ * K * Aᴴ * H₁) * Y) * H₂) * H₂inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMiddle, hH₂]
  exact ⟨hLeft, mul_eq_one_comm.1 hLeft⟩


/-- Vectorization is used only to prove Frobenius norm inequalities, without
installing a Frobenius matrix norm instance. -/
def rectFrobeniusVector {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin m) := toLp 2 (fun ij => A ij.1 ij.2)

theorem rectFrobeniusVector_norm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    ‖rectFrobeniusVector A‖ = Real.sqrt (rectFrobeniusSquared A) := by
  have hSquare : ‖rectFrobeniusVector A‖ ^ 2 = rectFrobeniusSquared A := by
    simpa [rectFrobeniusVector, rectFrobeniusSquared, Fintype.sum_prod_type] using
      EuclideanSpace.norm_sq_eq (rectFrobeniusVector A)
  rw [← hSquare, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem rectFrobeniusSqrt_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℂ) :
    Real.sqrt (rectFrobeniusSquared (A + B)) ≤
      Real.sqrt (rectFrobeniusSquared A) + Real.sqrt (rectFrobeniusSquared B) := by
  have hAdd : rectFrobeniusVector (A + B) = rectFrobeniusVector A + rectFrobeniusVector B := by
    ext ij
    rfl
  rw [← rectFrobeniusVector_norm, ← rectFrobeniusVector_norm, ← rectFrobeniusVector_norm, hAdd]
  exact norm_add_le _ _

theorem rectFrobeniusSquared_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    rectFrobeniusSquared (-A) = rectFrobeniusSquared A := by
  simp only [rectFrobeniusSquared, Matrix.neg_apply, norm_neg]

theorem rectFrobeniusSqrt_sub_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℂ) :
    Real.sqrt (rectFrobeniusSquared (A - B)) ≤
      Real.sqrt (rectFrobeniusSquared A) + Real.sqrt (rectFrobeniusSquared B) := by
  simpa only [sub_eq_add_neg, rectFrobeniusSquared_neg] using rectFrobeniusSqrt_add_le A (-B)

theorem rectFrobeniusSqrt_mul_left {n m l : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    Real.sqrt (rectFrobeniusSquared (A * B)) ≤ ‖A‖ * Real.sqrt (rectFrobeniusSquared B) := by
  have h := Real.sqrt_le_sqrt (rectFrobeniusSquared_mul_left A B)
  simpa only [Real.sqrt_mul (sq_nonneg ‖A‖), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg A)] using h

/-- Exact residual decomposition around the true scaled basis. -/
theorem residual_from_true_basis {n : ℕ} (B Xtrue X Z Mu : CMatrix n)
    (hTrue : B * Xtrue = Xtrue * Mu) :
    X * Z - B * X = (X - Xtrue) * Z - B * (X - Xtrue) + Xtrue * (Z - Mu) := by
  calc
    X * Z - B * X = (X - Xtrue) * Z - B * (X - Xtrue) + (Xtrue * Z - B * Xtrue) := by noncomm_ring
    _ = (X - Xtrue) * Z - B * (X - Xtrue) + Xtrue * (Z - Mu) := by rw [hTrue]; noncomm_ring

/-- Both the basis-vector error and matched-node error enter the Frobenius
residual bound explicitly, in the source's original Euclidean coordinates. -/
theorem residual_frobenius_from_basis_and_nodes {n : ℕ} (B Xtrue X Z Mu : CMatrix n)
    (hTrue : B * Xtrue = Xtrue * Mu) :
    Real.sqrt (frobeniusSquared (X * Z - B * X)) ≤
      (‖Z‖ + ‖B‖) * Real.sqrt (frobeniusSquared (X - Xtrue)) +
        Real.sqrt (frobeniusSquared Xtrue) * ‖Z - Mu‖ := by
  have hTriangle := rectFrobeniusSqrt_add_le
    ((X - Xtrue) * Z - B * (X - Xtrue)) (Xtrue * (Z - Mu))
  have hSub := rectFrobeniusSqrt_sub_le ((X - Xtrue) * Z) (B * (X - Xtrue))
  have hRight := rectFrobeniusSqrt_mul_right (X - Xtrue) Z
  have hLeft := rectFrobeniusSqrt_mul_left B (X - Xtrue)
  have hNode := rectFrobeniusSqrt_mul_right Xtrue (Z - Mu)
  simp only [rectFrobeniusSquared_square] at hTriangle hSub hRight hLeft hNode
  rw [residual_from_true_basis B Xtrue X Z Mu hTrue]
  nlinarith


/-- The source reference-coordinate resolvent array, including arbitrary
column scalings through the stored generator Cgen. -/
def resolventArray {n r : ℕ} (eigenvals z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (Cgen : Matrix (Fin r) (Fin n) ℂ) : CMatrix n :=
  fun i j => (z j - eigenvals i)⁻¹ * (Q * Cgen) i j

theorem resolventArray_displacement {n r : ℕ} (eigenvals z : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (Cgen : Matrix (Fin r) (Fin n) ℂ)
    (hAway : ∀ i j, z j ≠ eigenvals i) :
    Matrix.diagonal eigenvals * resolventArray eigenvals z Q Cgen -
      resolventArray eigenvals z Q Cgen * Matrix.diagonal z = -(Q * Cgen) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, resolventArray, Matrix.neg_apply]
  field_simp [sub_ne_zero.mpr (hAway i j)]
  ring

theorem resolvent_array_correction_thin_factors {n r s : ℕ} (B X₀ W₀ W : CMatrix n)
    (eigenvals z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (Cgen : Matrix (Fin r) (Fin n) ℂ) (hW₀X₀ : W₀ * X₀ = 1)
    (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hAway : ∀ i j, z j ≠ eigenvals i) :
    ((X₀ * resolventArray eigenvals z Q Cgen) * Matrix.diagonal z -
      B * (X₀ * resolventArray eigenvals z Q Cgen)) * W =
        (X₀ * Q) * ((Cgen - F * Sᴴ * resolventArray eigenvals z Q Cgen) * W) :=
  original_correction_thin_factors B X₀ W₀ (Matrix.diagonal eigenvals) (resolventArray eigenvals z Q Cgen)
    (Matrix.diagonal z) W Q F S Cgen hW₀X₀ hB (resolventArray_displacement eigenvals z Q Cgen hAway)

/-- The precise inverse constant from scaled true columns of length at least
one half and the true projector bounds. -/
theorem inverse_norm_from_projectors {n : ℕ} (Xtrue V : CMatrix n) (P : ℝ) (hP : 0 ≤ P)
    (hColumns : ∀ i, (1 / 4 : ℝ) ≤ ∑ j, ‖Xtrue j i‖ ^ 2)
    (hProjectors : ∀ i, ‖basisProjector Xtrue V i‖ ≤ P) :
    ‖V‖ ≤ 2 * Real.sqrt (n : ℝ) * P := by
  have hRows (i : Fin n) : (∑ j, ‖V i j‖ ^ 2) ≤ 4 * P ^ 2 := by
    have hRowNonneg : 0 ≤ ∑ j, ‖V i j‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hProduct := basisProjector_square_norm Xtrue V i
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) (hProjectors i) 2
    have hCol := hColumns i
    nlinarith
  have hFrob : frobeniusSquared V ≤ (n : ℝ) * (4 * P ^ 2) := by
    unfold frobeniusSquared
    calc
      (∑ i, ∑ j, ‖V i j‖ ^ 2) ≤ ∑ _i : Fin n, 4 * P ^ 2 := Finset.sum_le_sum (fun i _ => hRows i)
      _ = (n : ℝ) * (4 * P ^ 2) := by simp
  apply (sq_le_sq₀ (norm_nonneg V) (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ) * P)).mp
  calc
    ‖V‖ ^ 2 ≤ (n : ℝ) * (4 * P ^ 2) := (operatorNorm_square_le_frobeniusSquared V).trans hFrob
    _ = (2 * Real.sqrt (n : ℝ) * P) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring

/-- Explicit dyadic correction target from Proposition5.4, conditional on
its stated mathematical residual and basis-error budgets. -/
theorem exists_dyadic_frobenius_correction {n : ℕ} (B Xtrue V X Z : CMatrix n)
    (hTrueRight : Xtrue * V = 1) (hTrueLeft : V * Xtrue = 1) (M : ℝ) (hM : 0 < M)
    (hV : ‖V‖ ≤ M) (b : ℕ)
    (hError : M * Real.sqrt (frobeniusSquared (X - Xtrue)) ≤ 1 / 2)
    (hResidual : Real.sqrt (frobeniusSquared (X * Z - B * X)) ≤ ((2 : ℝ) ^ b)⁻¹ / (2 * M)) :
    ∃ W Δ : CMatrix n, X * W = 1 ∧ W * X = 1 ∧
      Δ = (X * Z - B * X) * W ∧ Real.sqrt (frobeniusSquared Δ) ≤ ((2 : ℝ) ^ b)⁻¹ ∧
      B + Δ = X * Z * W ∧ (B + Δ) * X = X * Z :=
  exists_frobenius_small_exact_correction B Xtrue V X Z hTrueRight hTrueLeft M ((2 : ℝ) ^ b)⁻¹
    hM (by positivity) hV hError hResidual

/-- Source Schur elimination with actual rectangular off-diagonal blocks. -/
theorem schur_left_elimination {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hKM : K * M = 1) :
    Matrix.fromCols (-(C * K)) (1 : CMatrix n) * Matrix.fromBlocks M B C D =
      Matrix.fromCols 0 (D - C * K * B) := by
  simp [Matrix.fromCols_mul_fromBlocks, Matrix.mul_assoc, hKM, sub_eq_add_neg, add_comm]

theorem schur_right_elimination {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hMK : M * K = 1) :
    Matrix.fromBlocks M B C D * Matrix.fromRows (-(K * B)) (1 : CMatrix n) =
      Matrix.fromRows 0 (D - C * K * B) := by
  have hMKB : M * (K * B) = B := by rw [← Matrix.mul_assoc, hMK, Matrix.one_mul]
  simp [Matrix.fromBlocks_mul_fromRows, Matrix.mul_assoc, hMKB, sub_eq_add_neg, add_comm]

/-- Multiplying the full displacement by the two source elimination factors
produces exactly the Schur displacement; no diagonal information is dropped. -/
theorem schur_displacement_transform {m n : ℕ} (M K D₁ : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D D₂ : CMatrix n)
    (hKM : K * M = 1) (hMK : M * K = 1) :
    Matrix.fromCols (-(C * K)) (1 : CMatrix n) *
      (Matrix.fromBlocks D₁ 0 0 D₂ * Matrix.fromBlocks M B C D -
        Matrix.fromBlocks M B C D * Matrix.fromBlocks D₁ 0 0 D₂) *
      Matrix.fromRows (-(K * B)) (1 : CMatrix n) =
        D₂ * (D - C * K * B) - (D - C * K * B) * D₂ := by
  let L := Matrix.fromCols (-(C * K)) (1 : CMatrix n)
  let R := Matrix.fromRows (-(K * B)) (1 : CMatrix n)
  let A := Matrix.fromBlocks M B C D
  let N := Matrix.fromBlocks D₁ 0 0 D₂
  change L * (N * A - A * N) * R = _
  calc
    L * (N * A - A * N) * R = (L * N) * (A * R) - (L * A) * (N * R) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (L * N) * Matrix.fromRows 0 (D - C * K * B) -
        Matrix.fromCols 0 (D - C * K * B) * (N * R) := by
      rw [schur_left_elimination M K B C D hKM, schur_right_elimination M K B C D hMK]
    _ = _ := by
      simp [L, R, N, Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows,
        Matrix.fromCols_mul_fromRows]

/-- The source Schur generator factors, of the same inner width k. -/
theorem schur_generator_factors {m n k : ℕ} (M K D₁ : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D D₂ : CMatrix n)
    (U₁ : Matrix (Fin m) (Fin k) ℂ) (U₂ : Matrix (Fin n) (Fin k) ℂ)
    (V₁ : Matrix (Fin k) (Fin m) ℂ) (V₂ : Matrix (Fin k) (Fin n) ℂ)
    (hKM : K * M = 1) (hMK : M * K = 1)
    (hDisp : Matrix.fromBlocks D₁ 0 0 D₂ * Matrix.fromBlocks M B C D -
      Matrix.fromBlocks M B C D * Matrix.fromBlocks D₁ 0 0 D₂ =
        Matrix.fromRows U₁ U₂ * Matrix.fromCols V₁ V₂) :
    D₂ * (D - C * K * B) - (D - C * K * B) * D₂ =
      (U₂ - C * K * U₁) * (V₂ - V₁ * K * B) := by
  rw [← schur_displacement_transform M K D₁ B C D D₂ hKM hMK, hDisp]
  calc
    _ = (Matrix.fromCols (-(C * K)) (1 : CMatrix n) * Matrix.fromRows U₁ U₂) *
        (Matrix.fromCols V₁ V₂ * Matrix.fromRows (-(K * B)) (1 : CMatrix n)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      simp [Matrix.fromCols_mul_fromRows, Matrix.mul_assoc, sub_eq_add_neg, add_comm]


/-- Gram invertibility itself supplies the auxiliary inverse used by the
four-factor identity; an inverse of H2 is not an application witness. -/
theorem inverse_from_auxiliary_gram_no_witness {n : ℕ} (H₁ Y H₂ A K : CMatrix n)
    (hA : A = H₁ * Y * H₂) (hGram : K * (Aᴴ * A) = 1) :
    (H₂ * K * Aᴴ * H₁) * Y = 1 ∧ Y * (H₂ * K * Aᴴ * H₁) = 1 := by
  let L := K * Aᴴ
  have hLA : L * A = 1 := by simpa only [L, Matrix.mul_assoc] using hGram
  have hAL : A * L = 1 := mul_eq_one_comm.1 hLA
  have hPair : (H₁ * Y) * (H₂ * L) = 1 := by
    calc
      (H₁ * Y) * (H₂ * L) = (H₁ * Y * H₂) * L := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hA]; exact hAL
  have hH₂ : H₂ * (L * (H₁ * Y)) = 1 := by
    simpa only [Matrix.mul_assoc] using (mul_eq_one_comm.1 hPair)
  exact inverse_from_auxiliary_gram H₁ Y H₂ A K (L * (H₁ * Y)) hA hGram hH₂

/-- The three source displacement products are stored as one thin product
whose inner index is the disjoint union of the three original widths. -/
theorem auxiliary_generator_product {n a w c : ℕ} (Dₐ Dᵦ Λ Z H₁ Y H₂ : CMatrix n)
    (U₁ : Matrix (Fin n) (Fin a) ℂ) (V₁ : Matrix (Fin a) (Fin n) ℂ)
    (U₂ : Matrix (Fin n) (Fin w) ℂ) (V₂ : Matrix (Fin w) (Fin n) ℂ)
    (U₃ : Matrix (Fin n) (Fin c) ℂ) (V₃ : Matrix (Fin c) (Fin n) ℂ)
    (hLeft : Dₐ * H₁ - H₁ * Λ = U₁ * V₁)
    (hMiddle : Λ * Y - Y * Z = U₂ * V₂)
    (hRight : Z * H₂ - H₂ * Dᵦ = U₃ * V₃) :
    Dₐ * (H₁ * Y * H₂) - (H₁ * Y * H₂) * Dᵦ =
      Matrix.fromCols U₁ (Matrix.fromCols (H₁ * U₂) (H₁ * Y * U₃)) *
        Matrix.fromRows (V₁ * Y * H₂) (Matrix.fromRows (V₂ * H₂) V₃) := by
  rw [auxiliary_node_displacement Dₐ Dᵦ Λ Z H₁ Y H₂, hLeft, hMiddle, hRight]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]
  abel

/-- Real auxiliary nodes make the Gram displacement a thin product of twice
the original width. The identity retains the equal-node diagonal separately. -/
theorem gram_displacement_double_factors {n w : ℕ} (Dₐ Dᵦ A : CMatrix n)
    (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ)
    (hSelfA : Dₐᴴ = Dₐ) (hSelfB : Dᵦᴴ = Dᵦ) (hDisp : Dₐ * A - A * Dᵦ = U * V) :
    Dᵦ * (Aᴴ * A) - (Aᴴ * A) * Dᵦ =
      Matrix.fromCols (Aᴴ * U) (-Vᴴ) * Matrix.fromRows V (Uᴴ * A) := by
  have hStar : (Dₐ * A - A * Dᵦ)ᴴ = Aᴴ * Dₐ - Dᵦ * Aᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSelfA, hSelfB]
  calc
    Dᵦ * (Aᴴ * A) - (Aᴴ * A) * Dᵦ =
        Aᴴ * (Dₐ * A - A * Dᵦ) - (Dₐ * A - A * Dᵦ)ᴴ * A := by rw [hStar]; noncomm_ring
    _ = Aᴴ * (U * V) - (U * V)ᴴ * A := by rw [hDisp]
    _ = _ := by
      simp only [Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_mul, Matrix.neg_mul,
        Matrix.mul_assoc, sub_eq_add_neg]

/-- The recursive block inverse, kept in elimination-factor form. -/
def schurBlockInverse {m n : ℕ} (K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (T : CMatrix n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 (-(K * B)) 0 1 * Matrix.fromBlocks K 0 0 T *
    Matrix.fromBlocks 1 0 (-(C * K)) 1

/-- The four explicit source inverse blocks, including the corrected leading diagonal block. -/
theorem schurBlockInverse_blocks {m n : ℕ} (K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (T : CMatrix n) :
    schurBlockInverse K B C T =
      Matrix.fromBlocks (K + K * B * T * C * K) (-(K * B * T)) (-(T * C * K)) T := by
  simp [schurBlockInverse, Matrix.fromBlocks_multiply, Matrix.mul_assoc]

/-- Recursive Schur inversion is exact once the principal and Schur inverses
have been certified. No full recursive machine-cost theorem is asserted. -/
theorem schurBlockInverse_correct {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D T : CMatrix n)
    (hKM : K * M = 1) (hTS : T * (D - C * K * B) = 1) :
    schurBlockInverse K B C T * Matrix.fromBlocks M B C D = 1 ∧
      Matrix.fromBlocks M B C D * schurBlockInverse K B C T = 1 := by
  simp only [Matrix.mul_assoc] at hTS
  have hLA : Matrix.fromBlocks (1 : CMatrix m) 0 (-(C * K)) (1 : CMatrix n) *
      Matrix.fromBlocks M B C D = Matrix.fromBlocks M B 0 (D - C * K * B) := by
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc, hKM, sub_eq_add_neg, add_comm]
  have hLeft : schurBlockInverse K B C T * Matrix.fromBlocks M B C D = 1 := by
    unfold schurBlockInverse
    simp only [Matrix.mul_assoc]
    rw [hLA]
    rw [← Matrix.mul_assoc]
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc, hKM, hTS, ← Matrix.fromBlocks_one]
  exact ⟨hLeft, mul_eq_one_comm.1 hLeft⟩


/-- Actual Cauchy entries used for the auxiliary node change. -/
def cauchyArray {n : ℕ} (a b : Fin n → ℂ) : CMatrix n := fun i j => (a i - b j)⁻¹

def onesColumn (n : ℕ) : Matrix (Fin n) (Fin 1) ℂ := fun _ _ => 1

def onesRow (n : ℕ) : Matrix (Fin 1) (Fin n) ℂ := fun _ _ => 1

/-- Each outer source displacement is an actual width-one product. -/
theorem cauchyArray_displacement {n : ℕ} (a b : Fin n → ℂ) (hDisjoint : ∀ i j, a i ≠ b j) :
    Matrix.diagonal a * cauchyArray a b - cauchyArray a b * Matrix.diagonal b =
      onesColumn n * onesRow n := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, cauchyArray]
  simp only [Matrix.mul_apply, onesColumn, onesRow, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  field_simp [sub_ne_zero.mpr (hDisjoint i j)]

/-- Actual Cauchy changes applied to the actual resolvent array give the
source width r+2 generators, without a supplied displacement witness. -/
theorem resolvent_cauchy_auxiliary_generators {n r : ℕ} (a b eigenvals z : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (Cgen : Matrix (Fin r) (Fin n) ℂ)
    (hLeft : ∀ i j, a i ≠ eigenvals j) (hAway : ∀ i j, z j ≠ eigenvals i)
    (hRight : ∀ i j, z i ≠ b j) :
    let H₁ := cauchyArray a eigenvals
    let H₂ := cauchyArray z b
    let Y := resolventArray eigenvals z Q Cgen
    Matrix.diagonal a * (H₁ * Y * H₂) - (H₁ * Y * H₂) * Matrix.diagonal b =
      Matrix.fromCols (onesColumn n) (Matrix.fromCols (H₁ * (-Q)) (H₁ * Y * onesColumn n)) *
        Matrix.fromRows (onesRow n * Y * H₂) (Matrix.fromRows (Cgen * H₂) (onesRow n)) ∧
      Fintype.card (Fin 1 ⊕ (Fin r ⊕ Fin 1)) = r + 2 := by
  dsimp only
  constructor
  · apply auxiliary_generator_product
      (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal eigenvals) (Matrix.diagonal z)
      (cauchyArray a eigenvals) (resolventArray eigenvals z Q Cgen) (cauchyArray z b)
      (onesColumn n) (onesRow n) (-Q) Cgen (onesColumn n) (onesRow n)
    · exact cauchyArray_displacement a eigenvals hLeft
    · rw [Matrix.neg_mul]
      exact resolventArray_displacement eigenvals z Q Cgen hAway
    · exact cauchyArray_displacement z b hRight
  · simp
    omega

end NLAStructuredCorrection

end

/-! Exact radial loss and all-trial source value retention from an explicit expanded-disk derivative cap. -/

noncomputable section

namespace NLARadialTrialRetention

open Set Metric NLAScalarNodeAvoidance

def radialIncrement (n : ℕ) : ℝ := 2 * (n : ℝ) / denominator n

def expandedRadius (n : ℕ) (h : ℝ) : ℝ := h * (1 + radialIncrement n)

def derivativeCap (n D : ℕ) (M h : ℝ) : ℝ :=
  (D : ℝ) * (1 + radialIncrement n) ^ D * M / h

theorem increment_pos (n : ℕ) (hn : 2 ≤ n) : 0 < radialIncrement n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDen := (denominator_bounds n hn).1
  exact div_pos (by positivity) (by linarith)

theorem degree_increment_le (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2) :
    (D : ℝ) * radialIncrement n ≤ 1 / 1000 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD' : (D : ℝ) ≤ 2 * n := by exact_mod_cast hD.trans (Nat.sub_le _ _)
  have hN2 : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hN4 : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hN2)]
  have hDen : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  rw [radialIncrement, ← mul_div_assoc]
  apply (div_le_iff₀ hDen).mpr
  dsimp only [denominator]
  have hMul := mul_nonneg (sub_nonneg.mpr hD') (show 0 ≤ (n : ℝ) by positivity)
  nlinarith

theorem exp_small_lt_two : Real.exp (1 / 1000 : ℝ) < 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num : (1 / 1000 : ℝ) < 1)
  norm_num at h ⊢
  linarith

theorem radial_power_lt_two (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2) :
    (1 + radialIncrement n) ^ D < 2 := by
  have hu := increment_pos n hn
  have hBase : 1 + radialIncrement n ≤ Real.exp (radialIncrement n) := by
    linarith [Real.add_one_le_exp (radialIncrement n)]
  calc
    _ ≤ (Real.exp (radialIncrement n)) ^ D := pow_le_pow_left₀ (by linarith) hBase D
    _ = Real.exp ((D : ℝ) * radialIncrement n) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 1000) := Real.exp_le_exp.mpr (degree_increment_le n D hn hD)
    _ < 2 := exp_small_lt_two

theorem radial_loss_lt_two_thousandths (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2) :
    radialIncrement n * D * (1 + radialIncrement n) ^ D < 2 / 1000 := by
  have hPow := radial_power_lt_two n D hn hD
  have hDu := degree_increment_le n D hn hD
  have hu := increment_pos n hn
  have hPow0 : 0 ≤ (1 + radialIncrement n) ^ D := by positivity
  calc
    _ ≤ (1 / 1000 : ℝ) * (1 + radialIncrement n) ^ D := by
      apply mul_le_mul_of_nonneg_right _ hPow0
      simpa only [mul_comm] using hDu
    _ < 2 / 1000 := by linarith

theorem radial_loss_lt_source_margin (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2) :
    radialIncrement n * D * (1 + radialIncrement n) ^ D < 2 / 25 := by
  have h := radial_loss_lt_two_thousandths n D hn hD
  linarith

theorem trial_offset_bounds (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2 * n) :
    0 ≤ (j : ℝ) / denominator n ∧ (j : ℝ) / denominator n ≤ radialIncrement n := by
  have hDen : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  have hj' : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj
  exact ⟨div_nonneg (Nat.cast_nonneg _) hDen.le,
    div_le_div_of_nonneg_right hj' hDen.le⟩

theorem trial_norm_eq (n j : ℕ) (hn : 2 ≤ n) (t₀ : ℂ) :
    ‖trialParameter n t₀ j‖ = ‖t₀‖ * (1 + (j : ℝ) / denominator n) := by
  have hDen : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  have hScale : 0 ≤ trialScale (denominator n) j := by
    dsimp only [trialScale]
    positivity
  rw [trialParameter, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hScale]
  rfl

theorem trial_distance_eq (n j : ℕ) (hn : 2 ≤ n) (t₀ : ℂ) :
    ‖trialParameter n t₀ j - t₀‖ = ‖t₀‖ * ((j : ℝ) / denominator n) := by
  have hDen : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  have hEq : trialParameter n t₀ j - t₀ = t₀ * (((j : ℝ) / denominator n : ℝ) : ℂ) := by
    simp only [trialParameter, trialScale, Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDen.le)]

theorem trial_and_center_in_expanded_disk (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2 * n)
    (h : ℝ) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h) :
    t₀ ∈ closedBall 0 (expandedRadius n h) ∧
      trialParameter n t₀ j ∈ closedBall 0 (expandedRadius n h) := by
  have hu := increment_pos n hn
  have hj' := trial_offset_bounds n j hn hj
  simp only [mem_closedBall, dist_zero_right]
  rw [trial_norm_eq n j hn t₀, ht₀]
  dsimp only [expandedRadius]
  constructor <;> nlinarith

theorem trial_distance_le (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2 * n)
    (h : ℝ) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h) :
    ‖trialParameter n t₀ j - t₀‖ ≤ h * radialIncrement n := by
  rw [trial_distance_eq n j hn t₀, ht₀]
  exact mul_le_mul_of_nonneg_left (trial_offset_bounds n j hn hj).2 hh.le

theorem derivativeCap_nonneg (n D : ℕ) (hn : 2 ≤ n) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h) :
    0 ≤ derivativeCap n D M h := by
  have hu := increment_pos n hn
  dsimp only [derivativeCap]
  positivity

theorem cap_times_displacement (n D : ℕ) (M h : ℝ) (hh : h ≠ 0) :
    derivativeCap n D M h * (h * radialIncrement n) =
      (radialIncrement n * D * (1 + radialIncrement n) ^ D) * M := by
  dsimp only [derivativeCap]
  field_simp

/-- All-trial source retention conditional on the actual expanded-disk
Lipschitz estimate. The initial phase may have any argument. -/
theorem all_trials_retain_of_lipschitz (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (g : ℂ → ℂ) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h)
    (hInitial : (49 / 50 : ℝ) * M ≤ ‖g t₀‖)
    (hLipschitz : ∀ x ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ∀ y ∈ closedBall (0 : ℂ) (expandedRadius n h),
        ‖g y - g x‖ ≤ derivativeCap n D M h * ‖y - x‖) :
    ∀ j : ℕ, j ≤ 2 * n → (9 / 10 : ℝ) * M ≤ ‖g (trialParameter n t₀ j)‖ := by
  intro j hj
  have hPoints := trial_and_center_in_expanded_disk n j hn hj h hh t₀ ht₀
  have hDiff := hLipschitz t₀ hPoints.1 (trialParameter n t₀ j) hPoints.2
  have hDist := trial_distance_le n j hn hj h hh t₀ ht₀
  have hCap := derivativeCap_nonneg n D hn M h hM hh
  have hError : ‖g (trialParameter n t₀ j) - g t₀‖ ≤
      (radialIncrement n * D * (1 + radialIncrement n) ^ D) * M := by
    exact (hDiff.trans (mul_le_mul_of_nonneg_left hDist hCap)).trans_eq
      (cap_times_displacement n D M h hh.ne')
  have hMargin := mul_le_mul_of_nonneg_right (radial_loss_lt_source_margin n D hn hD).le hM
  have hTri : ‖g t₀‖ ≤ ‖g (trialParameter n t₀ j) - g t₀‖ + ‖g (trialParameter n t₀ j)‖ := by
    simpa only [norm_sub_rev] using norm_le_norm_sub_add (g t₀) (g (trialParameter n t₀ j))
  linarith

/-- The Lipschitz estimate is derived from a genuine complex derivative
bound on the whole expanded disk. That bound is an explicit input, not a
claim that Bernstein or the exterior estimate was proved in this file. -/
theorem all_trials_retain_of_derivative_bound (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (g : ℂ → ℂ) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h)
    (hInitial : (49 / 50 : ℝ) * M ≤ ‖g t₀‖)
    (hDiff : ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h), DifferentiableAt ℂ g z)
    (hDerivative : ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ‖deriv g z‖ ≤ derivativeCap n D M h) :
    ∀ j : ℕ, j ≤ 2 * n → (9 / 10 : ℝ) * M ≤ ‖g (trialParameter n t₀ j)‖ := by
  apply all_trials_retain_of_lipschitz n D hn hD g M h hM hh t₀ ht₀ hInitial
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_deriv_le hDiff hDerivative
    (convex_closedBall (0 : ℂ) (expandedRadius n h)) hx hy

/-- Polynomial specialization. The exact expanded-disk bound on the
polynomial derivative remains explicit; no circle maximum or degree estimate
is substituted for it without a separate Bernstein/exterior proof. -/
theorem polynomial_all_trials_retain (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (g : Polynomial ℂ) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h)
    (hInitial : (49 / 50 : ℝ) * M ≤ ‖g.eval t₀‖)
    (hDerivative : ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ‖g.derivative.eval z‖ ≤ derivativeCap n D M h) :
    ∀ j : ℕ, j ≤ 2 * n → (9 / 10 : ℝ) * M ≤ ‖g.eval (trialParameter n t₀ j)‖ := by
  apply all_trials_retain_of_derivative_bound n D hn hD (fun z => g.eval z) M h hM hh t₀ ht₀ hInitial
    (fun z _ => g.differentiableAt)
  simpa only [Polynomial.deriv] using hDerivative

/-- The same actual trial simultaneously avoids the supplied old nodes and
retains the value. This is conditional mathematical existence; the expanded-
disk derivative bound and the initial phase guarantee remain explicit. -/
theorem exists_trial_retaining_value_and_nodes (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (p q g : Polynomial ℂ) (nodes : Finset ℂ) (hCard : nodes.card ≤ n)
    (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h)
    (t₀ : ℂ) (ht₀ : ‖t₀‖ = h) (hInitial : (49 / 50 : ℝ) * M ≤ ‖g.eval t₀‖)
    (hDerivative : ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ‖g.derivative.eval z‖ ≤ derivativeCap n D M h) :
    ∃ j : ℕ, j ≤ 2 * n ∧ (9 / 10 : ℝ) * M ≤ ‖g.eval (trialParameter n t₀ j)‖ ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n t₀ j) * q).eval ξ‖ := by
  obtain ⟨j, hj, hNode⟩ := polynomial_node_avoidance n hn p q nodes hCard hNodes t₀
  exact ⟨j, hj, polynomial_all_trials_retain n D hn hD g M h hM hh t₀ ht₀ hInitial hDerivative j hj, hNode⟩

end NLARadialTrialRetention

end

/-! Actual polynomial exterior and Bernstein bounds discharge the radial derivative-cap premise. -/

noncomputable section

namespace NLAPolynomialCircleBounds

open Set Metric Polynomial
open scoped Classical

theorem circle_bound_inside (p : Polynomial ℂ) (h M : ℝ) (hh : 0 < h)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ h) : ‖p.eval z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ)) (r := h))
    p.differentiable.diffContOnCl
  · intro w hw
    rw [frontier_ball (0 : ℂ) hh.ne'] at hw
    exact hCircle w (by simpa only [mem_sphere, dist_zero_right] using hw)
  · rw [closure_ball (0 : ℂ) hh.ne']
    simpa only [mem_closedBall, dist_zero_right] using hz

theorem reflect_eval_identity (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (z : ℂ) (hz : z ≠ 0) : (p.reflect D).eval z⁻¹ * z ^ D = p.eval z := by
  let _ : Invertible z := invertibleOfNonzero hz
  simpa only [eval₂_id, invOf_eq_inv] using
    Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z D p hDegree

theorem reflect_unit_circle_bound (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) :
    ∀ w : ℂ, ‖w‖ = 1 → ‖(p.reflect D).eval w‖ ≤ M := by
  intro w hw
  have hw0 : w ≠ 0 := by intro he; simp [he] at hw
  have hEq := congrArg norm (reflect_eval_identity p D hDegree w⁻¹ (inv_ne_zero hw0))
  simp only [inv_inv, norm_mul, norm_pow, norm_inv, hw, inv_one, one_pow, mul_one] at hEq
  exact hEq.trans_le (hCircle w⁻¹ (by simp only [norm_inv, hw, inv_one]))

/-- Exterior estimate on the unit circle, valid for constant and zero
polynomials and for any natural upper degree bound. -/
theorem unit_circle_exterior (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖p.eval z‖ ≤ ‖z‖ ^ D * M := by
  have hzPos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hzPos.ne'
  have hInv : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_eq_one_div]
    exact (div_le_iff₀ hzPos).mpr (by simpa using hz)
  have hInside := circle_bound_inside (p.reflect D) 1 M zero_lt_one
    (reflect_unit_circle_bound p D hDegree M hCircle) z⁻¹ hInv
  calc
    ‖p.eval z‖ = ‖(p.reflect D).eval z⁻¹‖ * ‖z‖ ^ D := by
      rw [← reflect_eval_identity p D hDegree z hz0, norm_mul, norm_pow]
    _ ≤ M * ‖z‖ ^ D := mul_le_mul_of_nonneg_right hInside (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

theorem top_coefficient_bound (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M) : ‖p.coeff D‖ ≤ M := by
  have h := circle_bound_inside (p.reflect D) 1 M zero_lt_one
    (reflect_unit_circle_bound p D hDegree M hCircle) 0 (by simp)
  rw [← coeff_zero_eq_eval_zero] at h
  simpa only [coeff_reflect, revAt_zero] using h

def perturbedPolynomial (p : Polynomial ℂ) (D : ℕ) (a : ℂ) : Polynomial ℂ :=
  C a * X ^ D - p

theorem perturbed_natDegree (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    (a : ℂ) (ha : M < ‖a‖) : (perturbedPolynomial p D a).natDegree = D := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [perturbedPolynomial, coeff_eq_zero_of_natDegree_lt (hDegree.trans_lt hk),
      show k ≠ D by omega]
  · have hTop := top_coefficient_bound p D hDegree M hCircle
    have hNe : a ≠ p.coeff D := by intro he; rw [he] at ha; linarith
    simpa only [perturbedPolynomial, coeff_sub, coeff_C_mul, coeff_X_pow, ite_true, mul_one]
      using sub_ne_zero.mpr hNe

/-- Exterior control puts every root strictly inside the unit disk when
the leading monomial coefficient has norm above the actual circle bound. -/
theorem perturbed_roots_inside (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    (a : ℂ) (ha : M < ‖a‖) : (perturbedPolynomial p D a).rootSet ℂ ⊆ ball 0 1 := by
  intro z hz
  have hRoot : (perturbedPolynomial p D a).eval z = 0 := by
    simpa only [coe_aeval_eq_eval] using (mem_rootSet.mp hz).2
  rw [mem_ball, dist_zero_right]
  by_contra hNot
  have hZ : 1 ≤ ‖z‖ := le_of_not_gt hNot
  have hEval : a * z ^ D = p.eval z := by
    apply sub_eq_zero.mp
    simpa only [perturbedPolynomial, eval_sub, eval_mul, eval_C, eval_pow, eval_X] using hRoot
  have hNorm : ‖a‖ * ‖z‖ ^ D = ‖p.eval z‖ := by
    simpa only [norm_mul, norm_pow] using congrArg norm hEval
  have hExterior := unit_circle_exterior p D hDegree M hCircle z hZ
  have hPositive : 0 < ‖z‖ ^ D := pow_pos (zero_lt_one.trans_le hZ) _
  have hStrict := mul_lt_mul_of_pos_right ha hPositive
  nlinarith

/-- Bernstein's circle derivative inequality, derived from reflection,
maximum modulus and Gauss-Lucas. No exterior/Bernstein premise is supplied.
Both the zero polynomial and natural degree bound zero are covered. -/
theorem unit_circle_bernstein (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (M : ℝ) (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖p.derivative.eval z‖ ≤ (D : ℝ) * M := by
  by_cases hD0 : D = 0
  · have hp0 : p.natDegree = 0 := by omega
    rw [derivative_eq_zero.mpr hp0, eval_zero, norm_zero, hD0]
    simp
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  by_contra hFail
  have hLarge : (D : ℝ) * M < ‖p.derivative.eval z‖ := lt_of_not_ge hFail
  let a : ℂ := p.derivative.eval z / ((D : ℂ) * z ^ (D - 1))
  have hDen : (D : ℂ) * z ^ (D - 1) ≠ 0 := mul_ne_zero hDC (pow_ne_zero _ hz0)
  have hNorm : ‖a‖ = ‖p.derivative.eval z‖ / (D : ℝ) := by
    simp [a, norm_pow, hz]
  have ha : M < ‖a‖ := by rw [hNorm]; exact (lt_div_iff₀ hDR).mpr (by nlinarith)
  let H := perturbedPolynomial p D a
  have hHD : H.natDegree = D := perturbed_natDegree p D hDegree M hCircle a ha
  have hHpos : 0 < H.degree := natDegree_pos_iff_degree_pos.mp (by simpa only [hHD] using hDpos)
  have hHderiv : H.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hMul : a * ((D : ℂ) * z ^ (D - 1)) = p.derivative.eval z := div_mul_cancel₀ _ hDen
  have hCritical : H.derivative.eval z = 0 := by
    have hEq : H.derivative.eval z = a * ((D : ℂ) * z ^ (D - 1)) - p.derivative.eval z := by
      simp [H, perturbedPolynomial, derivative_sub, derivative_X_pow]
    rw [hEq, hMul, sub_self]
  have hzCritical : z ∈ H.derivative.rootSet ℂ := by
    apply (mem_rootSet_of_ne hHderiv).mpr
    simpa only [coe_aeval_eq_eval] using hCritical
  have hHull := H.rootSet_derivative_subset_convexHull_rootSet hHpos hzCritical
  have hInside : z ∈ ball (0 : ℂ) 1 :=
    convexHull_min (perturbed_roots_inside p D hDegree M hCircle a ha) (convex_ball _ _) hHull
  simp only [mem_ball, dist_zero_right, hz, lt_self_iff_false] at hInside

def scaledPolynomial (p : Polynomial ℂ) (h : ℝ) : Polynomial ℂ :=
  p.comp (C (h : ℂ) * X)

theorem scaled_eval (p : Polynomial ℂ) (h : ℝ) (w : ℂ) :
    (scaledPolynomial p h).eval w = p.eval ((h : ℂ) * w) := by
  simp [scaledPolynomial]

theorem scaled_degree_le (p : Polynomial ℂ) (h : ℝ) :
    (scaledPolynomial p h).natDegree ≤ p.natDegree := by
  have hLinear : (C (h : ℂ) * X).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree hLinear).trans_eq (Nat.mul_one _))

theorem scaled_derivative_eval (p : Polynomial ℂ) (h : ℝ) (w : ℂ) :
    (scaledPolynomial p h).derivative.eval w = (h : ℂ) * p.derivative.eval ((h : ℂ) * w) := by
  simp [scaledPolynomial, derivative_comp]

theorem scaled_circle_bound (p : Polynomial ℂ) (h M : ℝ) (hh : 0 < h)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M) :
    ∀ w : ℂ, ‖w‖ = 1 → ‖(scaledPolynomial p h).eval w‖ ≤ M := by
  intro w hw
  rw [scaled_eval]
  apply hCircle
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, hw]

/-- Arbitrary positive-radius exterior bound, with actual circle control
and natural upper degree bound as the only polynomial estimates supplied. -/
theorem circle_exterior (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h M : ℝ) (hh : 0 < h) (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : h ≤ ‖z‖) : ‖p.eval z‖ ≤ (‖z‖ / h) ^ D * M := by
  have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hNorm : ‖z / (h : ℂ)‖ = ‖z‖ / h := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hInv : 1 ≤ ‖z / (h : ℂ)‖ := by rw [hNorm]; exact (one_le_div hh).mpr hz
  have h := unit_circle_exterior (scaledPolynomial p h) D ((scaled_degree_le p h).trans hDegree)
    M (scaled_circle_bound p h M hh hCircle) (z / (h : ℂ)) hInv
  simpa only [scaled_eval, mul_div_cancel₀ _ hC, hNorm] using h

/-- Bernstein at any positive radius, including constant/zero polynomials. -/
theorem circle_bernstein (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h M : ℝ) (hh : 0 < h) (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = h) : ‖p.derivative.eval z‖ ≤ (D : ℝ) * M / h := by
  have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hNorm : ‖z / (h : ℂ)‖ = 1 := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, hz, hh.ne']
  have hEstimate := unit_circle_bernstein (scaledPolynomial p h) D ((scaled_degree_le p h).trans hDegree)
    M (scaled_circle_bound p h M hh hCircle) (z / (h : ℂ)) hNorm
  have hProduct : h * ‖p.derivative.eval z‖ ≤ (D : ℝ) * M := by
    simpa only [scaled_derivative_eval, mul_div_cancel₀ _ hC, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using hEstimate
  exact (le_div_iff₀ hh).mpr (by nlinarith)

/-- The derivative maximum principle extends Bernstein to the whole disk. -/
theorem disk_bernstein (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h M : ℝ) (hh : 0 < h) (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ h) : ‖p.derivative.eval z‖ ≤ (D : ℝ) * M / h := by
  exact circle_bound_inside p.derivative h ((D : ℝ) * M / h) hh
    (fun w hw => circle_bernstein p D hDegree h M hh hCircle w hw) z hz

/-- Polynomial growth throughout an expanded disk, derived from the
original circle bound rather than an exterior-control hypothesis. -/
theorem expanded_disk_growth (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h M R : ℝ) (hh : 0 < h) (hR : h ≤ R)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) : ‖p.eval z‖ ≤ (R / h) ^ D * M := by
  apply circle_bound_inside p R ((R / h) ^ D * M) (hh.trans_le hR) _ z hz
  intro w hw
  simpa only [hw] using circle_exterior p D hDegree h M hh hCircle w (by simpa only [hw] using hR)

open NLARadialTrialRetention NLAScalarNodeAvoidance

/-- Discharge the exact derivative cap used by RadialTrialRetention from
actual degree and circle bounds. No derivative/Bernstein/exterior premise. -/
theorem radial_derivative_cap (n : ℕ) (hn : 2 ≤ n) (p : Polynomial ℂ) (D : ℕ)
    (hDegree : p.natDegree ≤ D) (h M : ℝ) (hh : 0 < h) (hM : 0 ≤ M)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖p.eval z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ‖p.derivative.eval z‖ ≤ derivativeCap n D M h := by
  have hu := increment_pos n hn
  have hR : h ≤ expandedRadius n h := by dsimp only [expandedRadius]; nlinarith
  have hRpos := hh.trans_le hR
  have hRatio : expandedRadius n h / h = 1 + radialIncrement n := by
    dsimp only [expandedRadius]
    field_simp
  have hOuter : ∀ w : ℂ, ‖w‖ = expandedRadius n h →
      ‖p.eval w‖ ≤ (1 + radialIncrement n) ^ D * M := by
    intro w hw
    have h := circle_exterior p D hDegree h M hh hCircle w (by simpa only [hw] using hR)
    simpa only [hw, hRatio] using h
  intro z hz
  have hz' : ‖z‖ ≤ expandedRadius n h := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hBernstein := disk_bernstein p D hDegree (expandedRadius n h)
    ((1 + radialIncrement n) ^ D * M) hRpos hOuter z hz'
  apply hBernstein.trans
  dsimp only [derivativeCap]
  have hNumerator : 0 ≤ (D : ℝ) * ((1 + radialIncrement n) ^ D * M) := by positivity
  convert div_le_div_of_nonneg_left hNumerator hh hR using 1; ring

/-- Source all-trial retention with the previous derivative-bound premise
fully discharged from actual polynomial degree and circle control. -/
theorem all_trials_retain_from_circle (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (g : Polynomial ℂ) (hDegree : g.natDegree ≤ D) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖g.eval z‖ ≤ M)
    (t₀ : ℂ) (ht₀ : ‖t₀‖ = h) (hInitial : (49 / 50 : ℝ) * M ≤ ‖g.eval t₀‖) :
    ∀ j : ℕ, j ≤ 2 * n → (9 / 10 : ℝ) * M ≤ ‖g.eval (trialParameter n t₀ j)‖ := by
  exact polynomial_all_trials_retain n D hn hD g M h hM hh t₀ ht₀ hInitial
    (radial_derivative_cap n hn g D hDegree h M hh hM hCircle)

theorem exists_trial_retaining_circle_value_and_nodes (n D : ℕ) (hn : 2 ≤ n)
    (hD : D ≤ 2 * n - 2) (p q g : Polynomial ℂ) (hDegree : g.natDegree ≤ D)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖g.eval z‖ ≤ M)
    (t₀ : ℂ) (ht₀ : ‖t₀‖ = h) (hInitial : (49 / 50 : ℝ) * M ≤ ‖g.eval t₀‖) :
    ∃ j : ℕ, j ≤ 2 * n ∧ (9 / 10 : ℝ) * M ≤ ‖g.eval (trialParameter n t₀ j)‖ ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n t₀ j) * q).eval ξ‖ := by
  exact exists_trial_retaining_value_and_nodes n D hn hD p q g nodes hCard hNodes M h hM hh t₀ ht₀ hInitial
    (radial_derivative_cap n hn g D hDegree h M hh hM hCircle)

end NLAPolynomialCircleBounds

end

/-! Rational quarter-arc coverage and actual two-Lipschitz circle sampling geometry. -/

noncomputable section

namespace NLACayleyCircleGrid

open Complex Set
open scoped Classical

/-- Rational circle arc used in the source phase grid. Evaluation requires
only field operations; this definition calls no trigonometric operation. -/
def cayleyArc (s : ℝ) : ℂ := (1 + Complex.I * (s : ℂ)) / (1 - Complex.I * (s : ℂ))

theorem denominator_re (s : ℝ) : (1 - Complex.I * (s : ℂ)).re = 1 := by simp

theorem denominator_ne_zero (s : ℝ) : (1 - Complex.I * (s : ℂ)) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simpa using he

theorem denominator_norm_ge_one (s : ℝ) : (1 : ℝ) ≤ ‖1 - Complex.I * (s : ℂ)‖ := by
  simpa only [denominator_re, abs_one] using Complex.abs_re_le_norm (1 - Complex.I * (s : ℂ))

theorem numerator_eq_star_denominator (s : ℝ) :
    (1 + Complex.I * (s : ℂ)) = star (1 - Complex.I * (s : ℂ)) := by
  apply Complex.ext <;> simp

theorem cayleyArc_norm (s : ℝ) : ‖cayleyArc s‖ = 1 := by
  rw [cayleyArc, norm_div, numerator_eq_star_denominator, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (denominator_ne_zero s))

theorem cayleyArc_sub (s t : ℝ) :
    cayleyArc s - cayleyArc t =
      (2 * Complex.I * ((s - t : ℝ) : ℂ)) /
        ((1 - Complex.I * (s : ℂ)) * (1 - Complex.I * (t : ℂ))) := by
  simp only [cayleyArc, Complex.ofReal_sub]
  field_simp [denominator_ne_zero s, denominator_ne_zero t] <;> ring

theorem cayleyArc_distance_le (s t : ℝ) : ‖cayleyArc s - cayleyArc t‖ ≤ 2 * |s - t| := by
  have hS := denominator_norm_ge_one s
  have hT := denominator_norm_ge_one t
  have hProd : 1 ≤ ‖1 - Complex.I * (s : ℂ)‖ * ‖1 - Complex.I * (t : ℂ)‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hT)]
  have hTwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [cayleyArc_sub]
  simp only [norm_div, norm_mul, hTwo, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one]
  exact div_le_self (by positivity) hProd

/-- Every point of the closed first quadrant of the unit circle lies on
this rational arc at an actual parameter in the closed unit interval. -/
theorem quadrant_point_on_arc (z : ℂ) (hz : ‖z‖ = 1) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) :
    ∃ s : ℝ, s ∈ Icc 0 1 ∧ cayleyArc s = z := by
  have hDen : 0 < 1 + z.re := by linarith
  have hY : z.im ≤ 1 := by
    have h := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
    simpa only [hz] using h
  have hUnit : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [hz, one_pow, Complex.normSq_apply, pow_two, mul_one] using (Complex.sq_norm z).symm
  refine ⟨z.im / (1 + z.re), ⟨div_nonneg hy hDen.le, ?_⟩, ?_⟩
  · exact (div_le_iff₀ hDen).mpr (by linarith)
  · unfold cayleyArc
    apply (div_eq_iff (denominator_ne_zero _)).mpr
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        zero_mul, zero_add, Complex.sub_re, Complex.mul_im, Complex.add_im,
        Complex.one_im, Complex.sub_im, zero_sub, mul_one, one_mul]
    all_goals field_simp [hDen.ne']
    all_goals nlinarith [hUnit]

theorem cayleyArc_re (s : ℝ) : (cayleyArc s).re = (1 - s ^ 2) / (1 + s ^ 2) := by
  simp [cayleyArc, Complex.div_re, Complex.normSq_apply, pow_two] <;> ring

theorem cayleyArc_im (s : ℝ) : (cayleyArc s).im = 2 * s / (1 + s ^ 2) := by
  simp [cayleyArc, Complex.div_im, Complex.normSq_apply, pow_two] <;> ring

def quarterTurn (k : Fin 4) : ℂ := Complex.I ^ k.val

theorem quarterTurn_norm (k : Fin 4) : ‖quarterTurn k‖ = 1 := by
  simp [quarterTurn, norm_pow]

theorem exists_quadrant_rotation (z : ℂ) :
    ∃ k : Fin 4, 0 ≤ ((quarterTurn k)⁻¹ * z).re ∧ 0 ≤ ((quarterTurn k)⁻¹ * z).im := by
  by_cases hx : 0 ≤ z.re
  · by_cases hy : 0 ≤ z.im
    · exact ⟨0, by simpa [quarterTurn] using hx, by simpa [quarterTurn] using hy⟩
    · have hyNeg : 0 ≤ -z.im := by linarith
      refine ⟨3, ?_, ?_⟩
      · simpa [quarterTurn, Complex.I_pow_three, Complex.inv_I, Complex.mul_re] using hyNeg
      · simpa [quarterTurn, Complex.I_pow_three, Complex.inv_I, Complex.mul_im] using hx
  · have hxNeg : 0 ≤ -z.re := by linarith
    by_cases hy : 0 ≤ z.im
    · refine ⟨1, ?_, ?_⟩
      · simpa [quarterTurn, Complex.inv_I, Complex.mul_re] using hy
      · simpa [quarterTurn, Complex.inv_I, Complex.mul_im] using hxNeg
    · have hyNeg : 0 ≤ -z.im := by linarith
      refine ⟨2, ?_, ?_⟩
      · simpa [quarterTurn, Complex.I_sq] using hxNeg
      · simpa [quarterTurn, Complex.I_sq] using hyNeg

theorem unit_point_on_quarter_arc (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ (k : Fin 4) (s : ℝ), s ∈ Icc 0 1 ∧ quarterTurn k * cayleyArc s = z := by
  obtain ⟨k, hx, hy⟩ := exists_quadrant_rotation z
  have hNorm : ‖(quarterTurn k)⁻¹ * z‖ = 1 := by
    simp only [norm_mul, norm_inv, quarterTurn_norm, hz, inv_one, mul_one]
  obtain ⟨s, hs, he⟩ := quadrant_point_on_arc _ hNorm hx hy
  refine ⟨k, s, hs, ?_⟩
  rw [he]
  have hq : quarterTurn k ≠ 0 := by
    intro h
    have hNormQ := quarterTurn_norm k
    simp [h] at hNormQ
  rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]

/-- Floor is used only to prove that the finite enumerated grid covers an
interval. No executed program is supplied a floor operation or its value. -/
theorem exists_grid_close (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Icc 0 1) :
    ∃ j : Fin (N + 1), |s - (j.val : ℝ) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
  let j := ⌊s * (N : ℝ)⌋₊
  have hNonneg : 0 ≤ s * (N : ℝ) := mul_nonneg hs.1 (Nat.cast_nonneg _)
  have hLe : s * (N : ℝ) ≤ (N : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg N)
  have hj : j ≤ N := Nat.floor_le_of_le hLe
  have hClose : |s * (N : ℝ) - (j : ℝ)| ≤ 1 := Nat.abs_sub_floor_le hNonneg
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
  have hEq : s - (j : ℝ) / (N : ℝ) = (s * (N : ℝ) - j) / (N : ℝ) := by
    field_simp [hNpos.ne']
  rw [hEq, abs_div, abs_of_pos hNpos]
  simpa only [one_div] using div_le_div_of_nonneg_right hClose hNpos.le

theorem unit_circle_grid_cover (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ (k : Fin 4) (j : Fin (N + 1)),
      ‖quarterTurn k * cayleyArc ((j.val : ℝ) / (N : ℝ)) - z‖ ≤ 2 / (N : ℝ) := by
  obtain ⟨k, s, hs, he⟩ := unit_point_on_quarter_arc z hz
  obtain ⟨j, hj⟩ := exists_grid_close N hN s hs
  refine ⟨k, j, ?_⟩
  rw [← he, ← mul_sub, norm_mul, quarterTurn_norm, one_mul]
  have hClose : |(j.val : ℝ) / (N : ℝ) - s| ≤ (N : ℝ)⁻¹ := by
    simpa only [abs_sub_comm] using hj
  exact (cayleyArc_distance_le _ _).trans (by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hClose (by norm_num : (0 : ℝ) ≤ 2))

end NLACayleyCircleGrid

end

/-! Actual compact-circle near-maximal rational samples with no maximum or derivative oracle. -/

noncomputable section

namespace NLACirclePhaseSampling

open Polynomial Complex Set Metric NLACayleyCircleGrid NLAPolynomialCircleBounds
open scoped Classical

def circleSample (h : ℝ) (N : ℕ) (k : Fin 4) (j : Fin (N + 1)) : ℂ :=
  (h : ℂ) * (quarterTurn k * cayleyArc ((j.val : ℝ) / (N : ℝ)))

def phaseMesh (D : ℕ) : ℕ := 100 * (D + 1)

theorem phaseMesh_positive (D : ℕ) : 0 < phaseMesh D :=
  Nat.mul_pos (by decide) (Nat.succ_pos D)

theorem sample_count_bound (D : ℕ) : 4 * (phaseMesh D + 1) ≤ 404 * (D + 1) := by
  simp only [phaseMesh]
  nlinarith

theorem circleSample_norm (h : ℝ) (hh : 0 < h) (N : ℕ) (k : Fin 4) (j : Fin (N + 1)) :
    ‖circleSample h N k j‖ = h := by
  simp [circleSample, norm_mul, cayleyArc_norm, quarterTurn_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]

theorem circle_grid_cover (h : ℝ) (hh : 0 < h) (N : ℕ) (hN : 0 < N)
    (z : ℂ) (hz : ‖z‖ = h) :
    ∃ (k : Fin 4) (j : Fin (N + 1)), ‖circleSample h N k j - z‖ ≤ 2 * h / (N : ℝ) := by
  have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hNorm : ‖z / (h : ℂ)‖ = 1 := by
    simp [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, hz, hh.ne']
  obtain ⟨k, j, hClose⟩ := unit_circle_grid_cover N hN (z / (h : ℂ)) hNorm
  refine ⟨k, j, ?_⟩
  have hEq : circleSample h N k j - z =
      (h : ℂ) * (quarterTurn k * cayleyArc ((j.val : ℝ) / (N : ℝ)) - z / (h : ℂ)) := by
    simp only [circleSample, mul_sub, mul_div_cancel₀ _ hC]
  rw [hEq, norm_mul]
  have hScale := mul_le_mul_of_nonneg_left hClose hh.le
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact hScale.trans_eq (by ring)

/-- Actual compact-circle attainment, including the zero polynomial. No
near-maximizer or maximum value is supplied to the sampling theorem. -/
theorem exists_polynomial_circle_max (p : Polynomial ℂ) (h : ℝ) (hh : 0 < h) :
    ∃ z : ℂ, ‖z‖ = h ∧ ∀ w : ℂ, ‖w‖ = h → ‖p.eval w‖ ≤ ‖p.eval z‖ := by
  have hNonempty : (sphere (0 : ℂ) h).Nonempty := by
    refine ⟨(h : ℂ), ?_⟩
    simp [mem_sphere, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  obtain ⟨z, hz, hMax⟩ := (isCompact_sphere (0 : ℂ) h).exists_isMaxOn hNonempty
    p.continuous.norm.continuousOn
  refine ⟨z, by simpa only [mem_sphere, dist_zero_right] using hz, ?_⟩
  intro w hw
  exact hMax (by simpa only [mem_sphere, dist_zero_right] using hw)

/-- The mesh loss is at most one fiftieth of the actual maximum. -/
theorem mesh_loss_bound (D : ℕ) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 < h) :
    ((D : ℝ) * M / h) * (2 * h / (phaseMesh D : ℝ)) ≤ (1 / 50 : ℝ) * M := by
  have hN : 0 < (phaseMesh D : ℝ) := by exact_mod_cast phaseMesh_positive D
  have hEq : ((D : ℝ) * M / h) * (2 * h / (phaseMesh D : ℝ)) =
      (2 * (D : ℝ) / (phaseMesh D : ℝ)) * M := by
    field_simp [hh.ne', hN.ne'] <;> ring
  rw [hEq]
  apply mul_le_mul_of_nonneg_right _ hM
  apply (div_le_iff₀ hN).mpr
  simp only [phaseMesh, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

/-- One of the explicitly enumerated rational samples attains at least
0.98 of every value on the circle. The true maximum, its location, and the
derivative bound are constructed in the proof, not input as oracles. -/
theorem exists_near_max_sample (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h : ℝ) (hh : 0 < h) :
    ∃ (k : Fin 4) (j : Fin (phaseMesh D + 1)), ∀ z : ℂ, ‖z‖ = h →
      (49 / 50 : ℝ) * ‖p.eval z‖ ≤ ‖p.eval (circleSample h (phaseMesh D) k j)‖ := by
  obtain ⟨zMax, hzMax, hMax⟩ := exists_polynomial_circle_max p h hh
  let M := ‖p.eval zMax‖
  have hM : 0 ≤ M := norm_nonneg _
  obtain ⟨k, j, hClose⟩ := circle_grid_cover h hh (phaseMesh D) (phaseMesh_positive D) zMax hzMax
  have hCap : 0 ≤ (D : ℝ) * M / h := by positivity
  have hDeriv : ∀ z ∈ closedBall (0 : ℂ) h,
      ‖deriv (fun w => p.eval w) z‖ ≤ (D : ℝ) * M / h := by
    intro z hz
    have hzNorm : ‖z‖ ≤ h := by simpa only [mem_closedBall, dist_zero_right] using hz
    simpa only [Polynomial.deriv] using disk_bernstein p D hDegree h M hh hMax z hzNorm
  have hDiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ closedBall (0 : ℂ) h) => p.differentiableAt) hDeriv
    (convex_closedBall (0 : ℂ) h)
    (show zMax ∈ closedBall (0 : ℂ) h by
      simpa only [mem_closedBall, dist_zero_right, hzMax] using (le_rfl : h ≤ h))
    (show circleSample h (phaseMesh D) k j ∈ closedBall (0 : ℂ) h by
      simpa only [mem_closedBall, dist_zero_right, circleSample_norm h hh] using (le_rfl : h ≤ h))
  have hError : ‖p.eval (circleSample h (phaseMesh D) k j) - p.eval zMax‖ ≤ (1 / 50 : ℝ) * M :=
    (hDiff.trans (mul_le_mul_of_nonneg_left hClose hCap)).trans (mesh_loss_bound D M h hM hh)
  have hTriangle : M ≤ ‖p.eval (circleSample h (phaseMesh D) k j) - p.eval zMax‖ +
      ‖p.eval (circleSample h (phaseMesh D) k j)‖ := by
    simpa only [M, norm_sub_rev] using
      norm_le_norm_sub_add (p.eval zMax) (p.eval (circleSample h (phaseMesh D) k j))
  refine ⟨k, j, ?_⟩
  intro z hz
  have hBound : ‖p.eval z‖ ≤ M := hMax z hz
  linarith

end NLACirclePhaseSampling

end

/-! Finite-sample membership and domination imply the actual circle near-maximum contract. -/

noncomputable section

namespace NLACirclePhaseSelection

open Polynomial Complex Set Metric NLACirclePhaseSampling
open scoped Classical

/-- A computed finite-grid maximizer inherits the genuine circle guarantee.
Only domination of the explicitly enumerated finite samples is required. -/
theorem near_max_of_sample_domination (p : Polynomial ℂ) (D : ℕ)
    (hDegree : p.natDegree ≤ D) (h : ℝ) (hh : 0 < h) (t₀ : ℂ)
    (hDom : ∀ (k : Fin 4) (j : Fin (phaseMesh D + 1)),
      ‖p.eval (circleSample h (phaseMesh D) k j)‖ ≤ ‖p.eval t₀‖) :
    ∀ z : ℂ, ‖z‖ = h → (49 / 50 : ℝ) * ‖p.eval z‖ ≤ ‖p.eval t₀‖ := by
  obtain ⟨k, j, hNear⟩ := exists_near_max_sample p D hDegree h hh
  exact fun z hz => (hNear z hz).trans (hDom k j)

theorem circle_sup_bound_of_sample_domination (p : Polynomial ℂ) (D : ℕ)
    (hDegree : p.natDegree ≤ D) (h : ℝ) (hh : 0 < h) (t₀ : ℂ)
    (hDom : ∀ (k : Fin 4) (j : Fin (phaseMesh D + 1)),
      ‖p.eval (circleSample h (phaseMesh D) k j)‖ ≤ ‖p.eval t₀‖) :
    (49 / 50 : ℝ) * sSup ((fun z => ‖p.eval z‖) '' sphere (0 : ℂ) h) ≤ ‖p.eval t₀‖ := by
  obtain ⟨zMax, hzMax, hMax⟩ := exists_polynomial_circle_max p h hh
  have hGreatest : IsGreatest ((fun z => ‖p.eval z‖) '' sphere (0 : ℂ) h) ‖p.eval zMax‖ := by
    refine ⟨⟨zMax, ?_, rfl⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right] using hzMax
    · rintro y ⟨z, hz, rfl⟩
      exact hMax z (by simpa only [mem_sphere, dist_zero_right] using hz)
  rw [hGreatest.csSup_eq]
  exact near_max_of_sample_domination p D hDegree h hh t₀ hDom zMax hzMax

/-- Exact target for a generated-samples/evaluation/argmax machine: an
actual selected sample on the circle and the actual near-maximum bound.
No true maximizer, derivative cap or Bernstein witness is supplied. -/
theorem selected_sample_contract (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h : ℝ) (hh : 0 < h) (t₀ : ℂ)
    (hMember : ∃ (k : Fin 4) (j : Fin (phaseMesh D + 1)), t₀ = circleSample h (phaseMesh D) k j)
    (hDom : ∀ (k : Fin 4) (j : Fin (phaseMesh D + 1)),
      ‖p.eval (circleSample h (phaseMesh D) k j)‖ ≤ ‖p.eval t₀‖) :
    ‖t₀‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z => ‖p.eval z‖) '' sphere (0 : ℂ) h) ≤ ‖p.eval t₀‖ := by
  refine ⟨?_, circle_sup_bound_of_sample_domination p D hDegree h hh t₀ hDom⟩
  obtain ⟨k, j, rfl⟩ := hMember
  exact circleSample_norm h hh _ k j

end NLACirclePhaseSelection

end

/-! Actual ordinary phase and node-safe radial trial existence with all analytic witnesses discharged. -/

noncomputable section

namespace NLACirclePhaseNodeAssembly

open Polynomial Complex Set Metric NLACirclePhaseSampling NLACirclePhaseSelection
open NLAPolynomialCircleBounds NLARadialTrialRetention NLAScalarNodeAvoidance
open scoped Classical

/-- Actual-circle formulation of simultaneous radial retention and node
avoidance. The maximum value and expanded-disk derivative cap are derived. -/
theorem exists_safe_trial_from_circle_near_max
    (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (p q g : Polynomial ℂ) (hDegree : g.natDegree ≤ D)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (h : ℝ) (hh : 0 < h) (t₀ : ℂ) (ht₀ : ‖t₀‖ = h)
    (hNear : ∀ z : ℂ, ‖z‖ = h → (49 / 50 : ℝ) * ‖g.eval z‖ ≤ ‖g.eval t₀‖) :
    ∃ j : ℕ, j ≤ 2 * n ∧
      (∀ z : ℂ, ‖z‖ = h → (9 / 10 : ℝ) * ‖g.eval z‖ ≤
        ‖g.eval (trialParameter n t₀ j)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n t₀ j) * q).eval ξ‖ := by
  obtain ⟨zMax, hzMax, hMax⟩ := exists_polynomial_circle_max g h hh
  obtain ⟨j, hj, hRetain, hSafe⟩ := exists_trial_retaining_circle_value_and_nodes
    n D hn hD p q g hDegree nodes hCard hNodes (‖g.eval zMax‖) h
    (norm_nonneg _) hh hMax t₀ ht₀ (hNear zMax hzMax)
  refine ⟨j, hj, ?_, hSafe⟩
  intro z hz
  exact (mul_le_mul_of_nonneg_left (hMax z hz) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hRetain

/-- The only phase obligations remaining for a machine are membership in
the explicit rational grid and domination of those finitely many samples. -/
theorem exists_safe_trial_from_sample_domination
    (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (p q g : Polynomial ℂ) (hDegree : g.natDegree ≤ D)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (h : ℝ) (hh : 0 < h) (t₀ : ℂ)
    (hMember : ∃ (k : Fin 4) (j : Fin (phaseMesh D + 1)),
      t₀ = circleSample h (phaseMesh D) k j)
    (hDom : ∀ (k : Fin 4) (j : Fin (phaseMesh D + 1)),
      ‖g.eval (circleSample h (phaseMesh D) k j)‖ ≤ ‖g.eval t₀‖) :
    ‖t₀‖ = h ∧ ∃ j : ℕ, j ≤ 2 * n ∧
      (∀ z : ℂ, ‖z‖ = h → (9 / 10 : ℝ) * ‖g.eval z‖ ≤
        ‖g.eval (trialParameter n t₀ j)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n t₀ j) * q).eval ξ‖ := by
  have ht₀ := (selected_sample_contract g D hDegree h hh t₀ hMember hDom).1
  exact ⟨ht₀, exists_safe_trial_from_circle_near_max n D hn hD p q g hDegree
    nodes hCard hNodes h hh t₀ ht₀
    (near_max_of_sample_domination g D hDegree h hh t₀ hDom)⟩

/-- Mathematical parameter-choice conclusion with every analytic phase
witness discharged. This existence theorem does not assert a program or
the manuscript's fast polynomial construction/evaluation running time. -/
theorem exists_circle_phase_and_safe_trial
    (n D : ℕ) (hn : 2 ≤ n) (hD : D ≤ 2 * n - 2)
    (p q g : Polynomial ℂ) (hDegree : g.natDegree ≤ D)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (h : ℝ) (hh : 0 < h) :
    ∃ (k : Fin 4) (i : Fin (phaseMesh D + 1)) (j : ℕ), j ≤ 2 * n ∧
      (∀ z : ℂ, ‖z‖ = h → (49 / 50 : ℝ) * ‖g.eval z‖ ≤
        ‖g.eval (circleSample h (phaseMesh D) k i)‖) ∧
      (∀ z : ℂ, ‖z‖ = h → (9 / 10 : ℝ) * ‖g.eval z‖ ≤
        ‖g.eval (trialParameter n (circleSample h (phaseMesh D) k i) j)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n (circleSample h (phaseMesh D) k i) j) * q).eval ξ‖ := by
  obtain ⟨k, i, hNear⟩ := exists_near_max_sample g D hDegree h hh
  obtain ⟨j, hj, hRetain, hSafe⟩ := exists_safe_trial_from_circle_near_max n D hn hD p q g
    hDegree nodes hCard hNodes h hh (circleSample h (phaseMesh D) k i)
    (circleSample_norm h hh _ k i) hNear
  exact ⟨k, i, j, hj, hNear, hRetain, hSafe⟩

end NLACirclePhaseNodeAssembly

end

/-! Sharp two-n-minus-two parameter discriminant degree and exact monic-pencil specialization. -/

noncomputable section

namespace NLAParameterDiscriminantDegree

open Polynomial NLAGcdPencilReduction
open scoped BigOperators

/-- Every critical-value factor is at most linear in the parameter. -/
theorem criticalValueFactor_natDegree (f q : Polynomial ℂ) (w : ℂ) :
    (NLACriticalResultant.criticalValueFactor f q w).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · exact (Polynomial.natDegree_mul_le).trans (by simp)

/-- This estimate retains repeated roots and is valid when a factor vanishes. -/
theorem criticalValueProduct_natDegree (f q : Polynomial ℂ) (s : Multiset ℂ) :
    (s.map (NLACriticalResultant.criticalValueFactor f q)).prod.natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (criticalValueFactor_natDegree f q w) ih).trans (by omega))

/-- The critical-value polynomial has parameter degree at most the degree of
its spectral root polynomial, even if the latter or its scalar is zero. -/
theorem criticalValuePolynomial_natDegree (f q R : Polynomial ℂ) :
    (NLACriticalResultant.criticalValuePolynomial f q R).natDegree ≤ R.natDegree := by
  unfold NLACriticalResultant.criticalValuePolynomial
  exact Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C, zero_add] using
      (criticalValueProduct_natDegree f q R.roots).trans (Polynomial.card_roots' R))

/-- Strictly lower denominator degree yields the sharp critical-polynomial
bound. Constant denominators, including zero, are included. -/
theorem criticalPolynomial_natDegree (f q : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) :
    (NLACriticalResultant.criticalPolynomial f q).natDegree ≤ 2 * f.natDegree - 2 := by
  have hf : 1 ≤ f.natDegree := by omega
  by_cases hq : q.natDegree = 0
  · have hqd : q.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq, Polynomial.derivative_C]
    simp only [NLACriticalResultant.criticalPolynomial, hqd, mul_zero, sub_zero]
    have hb := Polynomial.natDegree_mul_le (p := f.derivative) (q := q)
    have hd := Polynomial.natDegree_derivative_le f
    omega
  · have hFirst : (f.derivative * q).natDegree ≤ 2 * f.natDegree - 2 := by
      have hb := Polynomial.natDegree_mul_le (p := f.derivative) (q := q)
      have hd := Polynomial.natDegree_derivative_le f
      omega
    have hSecond : (f * q.derivative).natDegree ≤ 2 * f.natDegree - 2 := by
      have hb := Polynomial.natDegree_mul_le (p := f) (q := q.derivative)
      have hd := Polynomial.natDegree_derivative_le q
      omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hFirst hSecond)

theorem movingDiscriminantPolynomial_natDegree (f q : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) :
    (NLACriticalResultant.movingDiscriminantPolynomial f q).natDegree ≤
      2 * f.natDegree - 2 := by
  unfold NLACriticalResultant.movingDiscriminantPolynomial
  exact Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C, zero_add] using
      (criticalValuePolynomial_natDegree f q (NLACriticalResultant.criticalPolynomial f q)).trans
        (criticalPolynomial_natDegree f q hdeg))

theorem stationaryResultantPolynomial_natDegree (h f v : Polynomial ℂ) :
    (NLADiscriminantProduct.stationaryResultantPolynomial h f v).natDegree ≤ h.natDegree := by
  exact (criticalValueProduct_natDegree f v h.roots).trans (Polynomial.card_roots' h)

theorem reducedMovingDiscriminant_natDegree (p q : Polynomial ℂ) (hp : p ≠ 0)
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) :
    (NLAPencilCollisionMultiplicity.reducedMovingDiscriminant p q).natDegree ≤
      2 * (movingNumerator p q).natDegree - 2 := by
  exact movingDiscriminantPolynomial_natDegree _ _ (reduced_natDegree_lt p q hp hq hdeg)

theorem reducedStationaryResultant_natDegree (p q : Polynomial ℂ) :
    (NLAPencilCollisionMultiplicity.reducedStationaryResultant p q).natDegree ≤
      (stationaryFactor p q).natDegree := by
  exact stationaryResultantPolynomial_natDegree _ _ _

theorem stationary_moving_natDegree (p q : Polynomial ℂ) (hp : p ≠ 0) :
    (stationaryFactor p q).natDegree + (movingNumerator p q).natDegree = p.natDegree := by
  rw [← Polynomial.natDegree_mul (stationaryFactor_ne_zero p q hp)
    (movingNumerator_ne_zero p q hp), stationary_mul_movingNumerator p q hp]

/-- The zero perturbation is constant in the parameter; no nonzero-polynomial
premise is imposed on its discriminant. -/
theorem actual_discriminant_eq_constant_of_q_zero (p g : Polynomial ℂ)
    (hG : ∀ t : ℂ, g.eval t = p.discr) : g = C p.discr := by
  apply Polynomial.funext
  intro t
  simpa using hG t

/-- Any polynomial evaluating to the actual monic pencil discriminant has the
sharp parameter-degree bound. Repeated roots of p and q = 0 are allowed. -/
theorem actual_discriminant_natDegree (p q g : Polynomial ℂ) (hp : p.Monic)
    (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) :
    g.natDegree ≤ 2 * p.natDegree - 2 := by
  by_cases hq : q = 0
  · have hConstant : g = C p.discr := actual_discriminant_eq_constant_of_q_zero p g (by
      intro t
      simpa only [hq, mul_zero, sub_zero] using hG t)
    simp [hConstant]
  · rw [NLAPencilCollisionMultiplicity.reduced_discriminant_factorization p q g hp hq hdeg hG]
    have hM := reducedMovingDiscriminant_natDegree p q hp.ne_zero hq hdeg
    have hS := reducedStationaryResultant_natDegree p q
    have hDegrees := stationary_moving_natDegree p q hp.ne_zero
    have hPositive := movingNumerator_natDegree_pos p q hp.ne_zero hq hdeg
    have hPow := Polynomial.natDegree_pow_le
      (p := NLAPencilCollisionMultiplicity.reducedStationaryResultant p q) (n := 2)
    have hFirst := Polynomial.natDegree_mul_le
      (p := C (stationaryFactor p q).discr)
      (q := NLAPencilCollisionMultiplicity.reducedMovingDiscriminant p q)
    have hLast := Polynomial.natDegree_mul_le
      (p := C (stationaryFactor p q).discr * NLAPencilCollisionMultiplicity.reducedMovingDiscriminant p q)
      (q := NLAPencilCollisionMultiplicity.reducedStationaryResultant p q ^ 2)
    simp only [Polynomial.natDegree_C, zero_add] at hFirst
    omega

/-- A constructed generic parameter discriminant, using the actual normalized
gcd and its moving/stationary factors; the zero perturbation is constant. -/
def monicPencilDiscriminant (p q : Polynomial ℂ) : Polynomial ℂ :=
  if q = 0 then C p.discr else
    C (stationaryFactor p q).discr *
      NLAPencilCollisionMultiplicity.reducedMovingDiscriminant p q *
      NLAPencilCollisionMultiplicity.reducedStationaryResultant p q ^ 2

theorem monicPencilDiscriminant_eval (p q : Polynomial ℂ) (hp : p.Monic)
    (hdeg : q.natDegree < p.natDegree) (t : ℂ) :
    (monicPencilDiscriminant p q).eval t = (p - C t * q).discr := by
  by_cases hq : q = 0
  · simp [monicPencilDiscriminant, hq]
  · rw [monicPencilDiscriminant, ite_eq_right hq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      NLAPencilCollisionMultiplicity.reducedMovingDiscriminant_eval p q hp hq hdeg,
      NLAPencilCollisionMultiplicity.reducedStationaryResultant,
      NLADiscriminantProduct.stationaryResultantPolynomial_eval _ _ _
        (stationaryFactor_monic p q hp.ne_zero)]
    rw [← NLADiscriminantProduct.stationary_moving_discriminant
      (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q)
      (stationaryFactor_monic p q hp.ne_zero) (movingNumerator_monic p q hp)
      (reduced_natDegree_lt p q hp.ne_zero hq hdeg) t,
      stationary_mul_movingNumerator p q hp.ne_zero,
      stationary_mul_movingDenominator p q hp.ne_zero]

theorem monicPencilDiscriminant_natDegree (p q : Polynomial ℂ) (hp : p.Monic)
    (hdeg : q.natDegree < p.natDegree) :
    (monicPencilDiscriminant p q).natDegree ≤ 2 * p.natDegree - 2 := by
  exact actual_discriminant_natDegree p q _ hp hdeg
    (monicPencilDiscriminant_eval p q hp hdeg)

/-- The generic constructed polynomial equals every polynomial with the actual
discriminant evaluations, including the existing fixed-size matrix resultant. -/
theorem monicPencilDiscriminant_eq_actual (p q g : Polynomial ℂ) (hp : p.Monic)
    (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) :
    monicPencilDiscriminant p q = g := by
  apply Polynomial.funext
  intro t
  rw [monicPencilDiscriminant_eval p q hp hdeg t, hG t]

open DeterministicSpectralRegularisation

/-- The paper's actual matrix-pencil discriminant has parameter degree at most
2n-2. No separability, nonzero perturbation, or eigenbasis is assumed. -/
theorem pencilDiscriminantPolynomial_natDegree {n : ℕ} (hn : 1 ≤ n)
    (B : CMatrix n) (u v : Fin n → ℂ) :
    (pencilDiscriminantPolynomial B u v).natDegree ≤ 2 * n - 2 := by
  have h := actual_discriminant_natDegree B.charpoly (rankOnePencilCoefficient B u v)
    (pencilDiscriminantPolynomial B u v) B.charpoly_monic
    (by simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      rankOnePencilCoefficient_natDegree hn B u v)
    (by intro t
        rw [pencilDiscriminantPolynomial_eval hn B u v t, charpoly_rankOne_affine])
  simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using h

theorem pencilDiscriminantPolynomial_degree {n : ℕ} (hn : 1 ≤ n)
    (B : CMatrix n) (u v : Fin n → ℂ) :
    (pencilDiscriminantPolynomial B u v).degree ≤ ((2 * n - 2 : ℕ) : WithBot ℕ) := by
  exact Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (pencilDiscriminantPolynomial_natDegree hn B u v))

/-- The fixed-size resultant is the same parameter polynomial as the actual
gcd construction, rather than merely sharing its zero set. -/
theorem pencilDiscriminantPolynomial_eq_monicPencil {n : ℕ} (hn : 1 ≤ n)
    (B : CMatrix n) (u v : Fin n → ℂ) :
    pencilDiscriminantPolynomial B u v =
      monicPencilDiscriminant B.charpoly (rankOnePencilCoefficient B u v) := by
  symm
  apply monicPencilDiscriminant_eq_actual _ _ _ B.charpoly_monic
    (by simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      rankOnePencilCoefficient_natDegree hn B u v)
  intro t
  rw [pencilDiscriminantPolynomial_eval hn B u v t, charpoly_rankOne_affine]

end NLAParameterDiscriminantDegree

end

/-! Actual fixed22-entry complex Horner machine with exact outputs, frames and instruction cost. -/

noncomputable section

namespace NLAComplexHorner

open DeterministicSpectralRegularisation
open scoped BigOperators

/-- Ascending coefficients, evaluated from their highest stored index. -/
def hornerValue (c : ℕ → ℂ) (z : ℂ) (start : ℕ) : ℕ → ℂ
  | 0 => 0
  | count + 1 => c start + z * hornerValue c z (start + 1) count

theorem hornerValue_eq_sum (c : ℕ → ℂ) (z : ℂ) (start count : ℕ) :
    hornerValue c z start count = ∑ i ∈ Finset.range count, c (start + i) * z ^ i := by
  induction count generalizing start with
  | zero => simp [hornerValue]
  | succ count ih =>
      rw [hornerValue, ih, Finset.sum_range_succ']
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [add_comm (c start)]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      simp only [Nat.add_assoc, Nat.add_comm 1 i]
      ring

theorem hornerValue_eq_eval (p : Polynomial ℂ) (z : ℂ) (D : ℕ)
    (hD : p.natDegree ≤ D) :
    hornerValue p.coeff z 0 (D + 1) = p.eval z := by
  rw [hornerValue_eq_sum, Polynomial.eval_eq_sum_range' (n := D + 1) (by omega)]
  simp

/-- Fixed code: index0=count, index15=ascending coefficient base, real8/9=input.
Only indices1..4 and real0..6 are scratch; memory is read-only. -/
def hornerProgram : Program := [
  .literal 0 0 1,
  .literal 1 0 2,
  .indexLiteral 1 0 3,
  .indexLiteral 2 1 4,
  .indexLiteral 4 2 5,
  .indexMul 3 0 4 6,
  .indexAdd 3 15 3 7,
  .indexBranchLT 1 0 8 21,
  .indexSub 3 3 2 9,
  .read 3 3 10,
  .indexSub 3 3 2 11,
  .read 2 3 12,
  .mul 4 0 8 13,
  .mul 5 1 9 14,
  .sub 4 4 5 15,
  .mul 5 0 9 16,
  .mul 6 1 8 17,
  .add 5 5 6 18,
  .add 0 4 2 19,
  .add 1 5 3 20,
  .indexAdd 1 1 2 7,
  .halt]

theorem hornerProgram_length : hornerProgram.length = 22 := by decide

def inputValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩
def outputValue (s : MachineState) : ℂ := ⟨s.registers 0, s.registers 1⟩

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 7
    registers := Function.update (Function.update s.registers 0 0) 1 0
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 1 0) 2 1) 4 2) 3 (s.indices 15 + 2 * s.indices 0)}

def loadState (s : MachineState) (c : ℂ) : MachineState :=
  {s with
    pc := 12
    registers := Function.update (Function.update s.registers 3 c.im) 2 c.re
    indices := Function.update s.indices 3 (s.indices 3 - 2)}

def multiplyState (s : MachineState) : MachineState :=
  {s with
    pc := 18
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 4 (s.registers 0 * s.registers 8))
        5 (s.registers 1 * s.registers 9))
      4 (s.registers 0 * s.registers 8 - s.registers 1 * s.registers 9))
      5 (s.registers 0 * s.registers 9))
      6 (s.registers 1 * s.registers 8))
      5 (s.registers 0 * s.registers 9 + s.registers 1 * s.registers 8)}

def addState (s : MachineState) : MachineState :=
  {s with
    pc := 20
    registers := Function.update (Function.update s.registers 0 (s.registers 4 + s.registers 2))
      1 (s.registers 5 + s.registers 3)}

def rowResult (s : MachineState) (c : ℂ) : MachineState :=
  addState (multiplyState (loadState s c))

theorem horner_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute hornerProgram 7 s = some (readyState s) := by
  simp [execute, step, hornerProgram, hpc, readyState, Function.update_idem, Nat.mul_comm]

theorem horner_load_execute (s : MachineState) (c : ℂ) (hpc : s.pc = 8)
    (hOne : s.indices 2 = 1)
    (hRe : s.memory (s.indices 3 - 2) = c.re)
    (hIm : s.memory (s.indices 3 - 1) = c.im) :
    execute hornerProgram 4 s = some (loadState s c) := by
  simp [execute, step, hornerProgram, hpc, hOne, hRe, hIm, loadState,
    Nat.sub_sub, Function.update_idem]

theorem horner_multiply_execute (s : MachineState) (hpc : s.pc = 12) :
    execute hornerProgram 6 s = some (multiplyState s) := by
  simp [execute, step, hornerProgram, hpc, multiplyState]

theorem horner_add_execute (s : MachineState) (hpc : s.pc = 18) :
    execute hornerProgram 2 s = some (addState s) := by
  simp [execute, step, hornerProgram, hpc, addState]

theorem horner_row_execute (s : MachineState) (c : ℂ) (hpc : s.pc = 8)
    (hOne : s.indices 2 = 1)
    (hRe : s.memory (s.indices 3 - 2) = c.re)
    (hIm : s.memory (s.indices 3 - 1) = c.im) :
    execute hornerProgram 12 s = some (rowResult s c) := by
  have hL := horner_load_execute s c hpc hOne hRe hIm
  have hM := horner_multiply_execute (loadState s c) rfl
  have hA := horner_add_execute (multiplyState (loadState s c)) rfl
  change execute hornerProgram (4 + 6 + 2) s = _
  rw [execute_add, execute_add, hL]
  simpa only [Option.bind_some, hM, rowResult] using hA

theorem rowResult_value (s : MachineState) (c : ℂ) :
    outputValue (rowResult s c) = outputValue s * inputValue s + c := by
  apply Complex.ext <;>
    simp [outputValue, inputValue, rowResult, addState, multiplyState, loadState,
      Complex.mul_re, Complex.mul_im]

theorem rowResult_frame (s : MachineState) (c : ℂ) :
    (rowResult s c).pc = 20 ∧
    (rowResult s c).memory = s.memory ∧
    (rowResult s c).indices 3 = s.indices 3 - 2 ∧
    (∀ k, k ≠ 3 → (rowResult s c).indices k = s.indices k) ∧
    (∀ k, 7 ≤ k → (rowResult s c).registers k = s.registers k) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp [rowResult, addState, multiplyState, loadState]
  · intro k hk
    simp only [rowResult, addState, multiplyState, loadState, Function.update_of_ne hk]
  · intro k hk
    simp only [rowResult, addState, multiplyState, loadState]
    repeat rw [Function.update_of_ne (by omega)]

theorem rowResult_pc_update (s : MachineState) (c : ℂ) (pc : ℕ) :
    rowResult {s with pc := pc} c = rowResult s c := by
  cases s
  rfl

theorem rowResult_input (s : MachineState) (c : ℂ) :
    inputValue (rowResult s c) = inputValue s := by
  apply Complex.ext
  · exact (rowResult_frame s c).2.2.2.2 8 (by omega)
  · exact (rowResult_frame s c).2.2.2.2 9 (by omega)

structure HornerInvariant (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  value : outputValue s = hornerValue c z (count - j) j
  input : inputValue s = z
  memory : s.memory = initial.memory
  pointer : s.indices 3 = base + 2 * (count - j)
  registers : ∀ k, 7 ≤ k → s.registers k = initial.registers k
  indices : ∀ k, 5 ≤ k → s.indices k = initial.indices k

theorem hornerInvariant_pc (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) (pc : ℕ)
    (h : HornerInvariant count base c z initial j s) :
    HornerInvariant count base c z initial j {s with pc := pc} :=
  ⟨h.value, h.input, h.memory, h.pointer, h.registers, h.indices⟩

theorem hornerInvariant_next (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) (hj : j < count)
    (h : HornerInvariant count base c z initial j s) :
    HornerInvariant count base c z initial (j + 1)
      (countedLoopBump (rowResult s (c (count - (j + 1)))) 1 2 7) := by
  have hf := rowResult_frame s (c (count - (j + 1)))
  refine ⟨?_, ?_, h.memory, ?_, ?_, ?_⟩
  · change outputValue (rowResult s (c (count - (j + 1)))) = _
    rw [rowResult_value, h.value, h.input, hornerValue]
    have he : count - (j + 1) + 1 = count - j := by omega
    rw [he]
    ring
  · change inputValue (rowResult s (c (count - (j + 1)))) = z
    rw [rowResult_input, h.input]
  · change Function.update (rowResult s (c (count - (j + 1)))).indices 1
      ((rowResult s (c (count - (j + 1)))).indices 1 +
        (rowResult s (c (count - (j + 1)))).indices 2) 3 = _
    rw [Function.update_of_ne (by omega), hf.2.2.1, h.pointer]
    omega
  · intro k hk
    exact (hf.2.2.2.2 k hk).trans (h.registers k hk)
  · intro k hk
    change Function.update (rowResult s (c (count - (j + 1)))).indices 1
      ((rowResult s (c (count - (j + 1)))).indices 1 +
        (rowResult s (c (count - (j + 1)))).indices 2) k = _
    rw [Function.update_of_ne (by omega), hf.2.2.2.1 k (by omega)]
    exact h.indices k hk

/-- A loop body really performs twelve machine transitions. Both coefficient
loads come from ordinary memory; descending addresses are proved in range. -/
theorem horner_body (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) (hj : j < count)
    (hOne : s.indices 2 = 1)
    (h : HornerInvariant count base c z initial j s)
    (hMemory : ∀ i < count,
      initial.memory (base + 2 * i) = (c i).re ∧
      initial.memory (base + 2 * i + 1) = (c i).im) :
    execute hornerProgram 12 {s with pc := 8} =
      some (rowResult s (c (count - (j + 1)))) := by
  have hi : count - (j + 1) < count := by omega
  have hm := hMemory _ hi
  have hr : s.indices 3 - 2 = base + 2 * (count - (j + 1)) := by
    rw [h.pointer]
    omega
  have him : s.indices 3 - 1 = base + 2 * (count - (j + 1)) + 1 := by
    rw [h.pointer]
    omega
  have he := horner_row_execute {s with pc := 8} (c (count - (j + 1))) rfl hOne
    (by change s.memory (s.indices 3 - 2) = _; rw [h.memory, hr]; exact hm.1)
    (by change s.memory (s.indices 3 - 1) = _; rw [h.memory, him]; exact hm.2)
  simpa only [rowResult_pc_update] using he

/-- Exact loop cost, with every guard and counter increment counted. -/
theorem horner_loop (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState)
    (hMemory : ∀ i < count,
      initial.memory (base + 2 * i) = (c i).re ∧
      initial.memory (base + 2 * i + 1) = (c i).im)
    (remaining j : ℕ) (s : MachineState) (hCount : j + remaining = count)
    (hpc : s.pc = 7) (hLimit : s.indices 0 = count) (hCounter : s.indices 1 = j)
    (hOne : s.indices 2 = 1) (h : HornerInvariant count base c z initial j s) :
    ∃ final : MachineState,
      execute hornerProgram (14 * remaining + 1) s = some final ∧
      final.pc = 21 ∧ final.indices 0 = count ∧ final.indices 1 = count ∧
      final.indices 2 = 1 ∧ HornerInvariant count base c z initial count final := by
  induction remaining generalizing j s with
  | zero =>
      have hj : j = count := by omega
      rw [hj] at hCounter h
      refine ⟨{s with pc := 21}, ?_, rfl, hLimit, hCounter, hOne,
        hornerInvariant_pc _ _ _ _ _ _ _ _ h⟩
      simp [execute, step, hornerProgram, hpc, hLimit, hCounter]
  | succ remaining ih =>
      have hj : j < count := by omega
      let row := rowResult s (c (count - (j + 1)))
      let next := countedLoopBump row 1 2 7
      have hf := rowResult_frame s (c (count - (j + 1)))
      have heGuard : execute hornerProgram 1 s = some {s with pc := 8} := by
        simp [execute, step, hornerProgram, hpc, hLimit, hCounter, hj]
      have heBody : execute hornerProgram 12 {s with pc := 8} = some row :=
        horner_body count base c z initial j s hj hOne h hMemory
      have hrCounter : row.indices 1 = j := (hf.2.2.2.1 1 (by omega)).trans hCounter
      have hrOne : row.indices 2 = 1 := (hf.2.2.2.1 2 (by omega)).trans hOne
      have hrLimit : row.indices 0 = count := (hf.2.2.2.1 0 (by omega)).trans hLimit
      have heIncrement : execute hornerProgram 1 row = some next := by
        simp [execute, step, hornerProgram, hf.1, row, next, countedLoopBump]
      have hnCounter : next.indices 1 = j + 1 := by
        simp only [next, countedLoopBump, Function.update_self, hrCounter, hrOne]
      have hnLimit : next.indices 0 = count := by
        simpa only [next, countedLoopBump, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] using hrLimit
      have hnOne : next.indices 2 = 1 := by
        simpa only [next, countedLoopBump, Function.update_of_ne (by decide : (2 : ℕ) ≠ 1)] using hrOne
      obtain ⟨final, he, hp, hl, hc, ho, hi⟩ := ih (j + 1) next (by omega) rfl
        hnLimit hnCounter hnOne (hornerInvariant_next _ _ _ _ _ _ _ hj h)
      refine ⟨final, ?_, hp, hl, hc, ho, hi⟩
      have heTotal : execute hornerProgram (1 + 12 + 1 + (14 * remaining + 1)) s =
          some final := by
        rw [execute_add, execute_add, execute_add, heGuard, Option.bind_some,
          heBody, Option.bind_some, heIncrement, Option.bind_some]
        exact he
      have ht : 14 * (remaining + 1) + 1 = 1 + 12 + 1 + (14 * remaining + 1) := by omega
      rw [ht]
      exact heTotal

theorem readyState_invariant (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (hCount : initial.indices 0 = count)
    (hBase : initial.indices 15 = base) (hZ : inputValue initial = z) :
    HornerInvariant count base c z initial 0 (readyState initial) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [outputValue, readyState, hornerValue]
  · simpa [inputValue, readyState] using hZ
  · simp [readyState, hCount, hBase]
  · intro k hk
    simp only [readyState]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    simp only [readyState]
    repeat rw [Function.update_of_ne (by omega)]

/-- Full actual-memory Horner execution. Count zero is the empty zero polynomial;
all scratch starts arbitrary, and no division or coefficient oracle is used. -/
theorem hornerProgram_correct (count base : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 0 = count) (hBase : initial.indices 15 = base)
    (hZ : inputValue initial = z)
    (hMemory : ∀ i < count,
      initial.memory (base + 2 * i) = (c i).re ∧
      initial.memory (base + 2 * i + 1) = (c i).im) :
    ∃ final : MachineState,
      execute hornerProgram (14 * count + 8) initial = some final ∧
      Halted hornerProgram final ∧ final.pc = 21 ∧
      outputValue final = hornerValue c z 0 count ∧
      final.memory = initial.memory ∧ final.indices 0 = count ∧
      final.indices 3 = base ∧
      (∀ k, 5 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 7 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hp, hl, hc, ho, hi⟩ := horner_loop count base c z initial hMemory
    count 0 (readyState initial) (by omega) rfl
    (by simp [readyState, hCount]) (by simp [readyState]) (by simp [readyState])
    (readyState_invariant count base c z initial hCount hBase hZ)
  refine ⟨final, ?_, ?_, hp, ?_, hi.memory, hl, ?_, hi.indices, hi.registers⟩
  · have ht : 14 * count + 8 = 7 + (14 * count + 1) := by omega
    rw [ht, execute_add, horner_setup_execute initial hpc, Option.bind_some]
    exact he
  · simp [Halted, hornerProgram, hp]
  · simpa only [Nat.sub_self] using hi.value
  · simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hi.pointer

/-- Ordinary stored coefficients through D suffice, including leading zeros. -/
theorem hornerProgram_eval (p : Polynomial ℂ) (z : ℂ) (D base : ℕ)
    (hD : p.natDegree ≤ D) (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 0 = D + 1) (hBase : initial.indices 15 = base)
    (hZ : inputValue initial = z)
    (hMemory : ∀ i ≤ D,
      initial.memory (base + 2 * i) = (p.coeff i).re ∧
      initial.memory (base + 2 * i + 1) = (p.coeff i).im) :
    ∃ final : MachineState,
      execute hornerProgram (14 * (D + 1) + 8) initial = some final ∧
      Halted hornerProgram final ∧ final.pc = 21 ∧ outputValue final = p.eval z ∧
      final.memory = initial.memory ∧ final.indices 0 = D + 1 ∧
      final.indices 3 = base ∧
      (∀ k, 5 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 7 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hh, hp, hv, hm, hn, hb, hi, hr⟩ :=
    hornerProgram_correct (D + 1) base p.coeff z initial hpc hCount hBase hZ
      (by intro i hi; exact hMemory i (by omega))
  refine ⟨final, he, hh, hp, ?_, hm, hn, hb, hi, hr⟩
  rw [hv, hornerValue_eq_eval p z D hD]

theorem horner_cost_linear (D : ℕ) : 14 * (D + 1) + 8 ≤ 22 * (D + 1) := by omega

/-- Relocated fixed code reaches the caller's replacement instruction after
exactly the same charge. The replacement is fetched but not executed. -/
theorem hornerProgram_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (c : ℕ → ℂ) (z : ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hCount : initial.indices 0 = count)
    (hBase : initial.indices 15 = base) (hZ : inputValue initial = z)
    (hMemory : ∀ i < count,
      initial.memory (base + 2 * i) = (c i).re ∧
      initial.memory (base + 2 * i + 1) = (c i).im) :
    ∃ final : MachineState,
      execute (embedProgram before hornerProgram after stop) (14 * count + 8) initial =
        some final ∧
      (embedProgram before hornerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 21 ∧
      outputValue final = hornerValue c z 0 count ∧
      final.memory = initial.memory ∧ final.indices 0 = count ∧
      final.indices 3 = base ∧
      (∀ k, 5 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 7 ≤ k → final.registers k = initial.registers k) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, hv, hm, hn, hb, hi, hr⟩ :=
    hornerProgram_correct count base c z source rfl hCount hBase hZ hMemory
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, hv, hm, hn, hb, hi, hr⟩
  · have h := embedProgram_execute before hornerProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before hornerProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

/-- Source-facing polynomial evaluation inside an arbitrary static caller. -/
theorem hornerProgram_eval_in_caller (before after : Program) (stop : Instruction)
    (p : Polynomial ℂ) (z : ℂ) (D base : ℕ) (hD : p.natDegree ≤ D)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 0 = D + 1) (hBase : initial.indices 15 = base)
    (hZ : inputValue initial = z)
    (hMemory : ∀ i ≤ D,
      initial.memory (base + 2 * i) = (p.coeff i).re ∧
      initial.memory (base + 2 * i + 1) = (p.coeff i).im) :
    ∃ final : MachineState,
      execute (embedProgram before hornerProgram after stop) (14 * (D + 1) + 8) initial =
        some final ∧
      (embedProgram before hornerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 21 ∧ outputValue final = p.eval z ∧
      final.memory = initial.memory ∧ final.indices 0 = D + 1 ∧
      final.indices 3 = base ∧
      (∀ k, 5 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 7 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hh, hp, hv, hm, hn, hb, hi, hr⟩ :=
    hornerProgram_in_caller before after stop (D + 1) base p.coeff z initial hpc hCount hBase hZ
      (by intro i hi; exact hMemory i (by omega))
  refine ⟨final, he, hh, hp, ?_, hm, hn, hb, hi, hr⟩
  rw [hv, hornerValue_eq_eval p z D hD]

end NLAComplexHorner

end

/-! Actual fixed37-entry repeated-Horner array evaluation with disjoint-buffer preservation and exact cost. -/

noncomputable section

namespace NLAComplexPointEvaluation

open DeterministicSpectralRegularisation NLAComplexHorner

/-- Recover the exit-one fact already established by the frozen Horner loop. -/
theorem horner_exit_one (K cb : ℕ) (c : ℕ → ℂ) (z : ℂ)
    (s final : MachineState) (hpc : s.pc = 0) (hK : s.indices 0 = K)
    (hBase : s.indices 15 = cb) (hZ : inputValue s = z)
    (hMemory : ∀ i < K, s.memory (cb + 2 * i) = (c i).re ∧
      s.memory (cb + 2 * i + 1) = (c i).im)
    (he : execute hornerProgram (14 * K + 8) s = some final) :
    final.indices 2 = 1 := by
  obtain ⟨result, heLoop, hp, hl, hc, ho, hi⟩ :=
    horner_loop K cb c z s hMemory K 0 (readyState s) (by omega) rfl
      (by simp [readyState, hK]) (by simp [readyState]) (by simp [readyState])
      (readyState_invariant K cb c z s hK hBase hZ)
  have heFull : execute hornerProgram (14 * K + 8) s = some result := by
    have ht : 14 * K + 8 = 7 + (14 * K + 1) := by omega
    rw [ht, execute_add, horner_setup_execute s hpc, Option.bind_some]
    exact heLoop
  have hEq : final = result := Option.some.inj (he.symm.trans heFull)
  rw [hEq]
  exact ho

/-- The existing Horner caller trace, with its already-proved output constant. -/
theorem horner_in_caller_with_one (before after : Program) (stop : Instruction)
    (K cb : ℕ) (c : ℕ → ℂ) (z : ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hK : s.indices 0 = K)
    (hBase : s.indices 15 = cb) (hZ : inputValue s = z)
    (hMemory : ∀ i < K, s.memory (cb + 2 * i) = (c i).re ∧
      s.memory (cb + 2 * i + 1) = (c i).im) :
    ∃ final : MachineState,
      execute (embedProgram before hornerProgram after stop) (14 * K + 8) s = some final ∧
      final.pc = before.length + 21 ∧ outputValue final = hornerValue c z 0 K ∧
      final.memory = s.memory ∧ final.indices 0 = K ∧ final.indices 2 = 1 ∧
      (∀ k, 5 ≤ k → final.indices k = s.indices k) ∧
      (∀ k, 7 ≤ k → final.registers k = s.registers k) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨result, he, hh, hp, hv, hm, hn, hb, hi, hr⟩ :=
    hornerProgram_correct K cb c z source rfl hK hBase hZ hMemory
  have hOne := horner_exit_one K cb c z source result rfl hK hBase hZ hMemory he
  have hSource : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, hv, hm, hn, hOne, hi, hr⟩
  · have h := embedProgram_execute before hornerProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · change before.length + result.pc = _
    rw [hp]

/-- Setup and ordinary point loading. Inputs: index0=N, index5=point base,
index6=result base, index15=coefficient base, index16=coefficient count K. -/
def pointPrefix : Program := [
  .indexLiteral 1 0 1,
  .indexAdd 8 0 1 2,
  .indexLiteral 7 0 3,
  .indexAdd 0 16 1 4,
  .indexLiteral 2 1 5,
  .indexBranchLT 7 8 6 36,
  .read 8 5 7,
  .indexAdd 5 5 2 8,
  .read 9 5 9,
  .indexAdd 5 5 2 10]

def pointSuffix : Program := [
  .indexAdd 6 6 2 33,
  .write 6 1 34,
  .indexAdd 6 6 2 35,
  .indexAdd 7 7 2 5,
  .halt]

/-- Fixed37-entry whole-array program. The replaced Horner halt is the first
output write; it is executed and charged by the surrounding point loop. -/
def pointEvaluationProgram : Program :=
  embedProgram pointPrefix hornerProgram pointSuffix (.write 6 0 32)

theorem pointPrefix_length : pointPrefix.length = 10 := by decide
theorem pointSuffix_length : pointSuffix.length = 5 := by decide
theorem pointEvaluationProgram_length : pointEvaluationProgram.length = 37 := by decide

def pointReady (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 1 0) 8 (s.indices 0)) 7 0) 0 (s.indices 16)) 2 1}

def pointLoaded (s : MachineState) (z : ℂ) : MachineState :=
  {s with
    pc := 10
    registers := Function.update (Function.update s.registers 8 z.re) 9 z.im
    indices := Function.update s.indices 5 (s.indices 5 + 2)}

def pointStored (s : MachineState) : MachineState :=
  {s with
    pc := 35
    memory := Function.update (Function.update s.memory (s.indices 6) (s.registers 0))
      (s.indices 6 + 1) (s.registers 1)
    indices := Function.update s.indices 6 (s.indices 6 + 2)}

theorem point_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute pointEvaluationProgram 5 s = some (pointReady s) := by
  simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix, pointSuffix,
    hpc, pointReady]

theorem point_load_execute (s : MachineState) (z : ℂ) (hpc : s.pc = 6)
    (hOne : s.indices 2 = 1)
    (hRe : s.memory (s.indices 5) = z.re)
    (hIm : s.memory (s.indices 5 + 1) = z.im) :
    execute pointEvaluationProgram 4 s = some (pointLoaded s z) := by
  simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix, pointSuffix,
    hpc, hOne, hRe, hIm, pointLoaded, Function.update_idem, Nat.add_assoc]

theorem point_store_execute (s : MachineState) (hpc : s.pc = 31)
    (hOne : s.indices 2 = 1) :
    execute pointEvaluationProgram 4 s = some (pointStored s) := by
  simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix, pointSuffix,
    hornerProgram, relocateInstruction, hpc, hOne, pointStored,
    Function.update_idem, Nat.add_assoc]

/-- Disjoint half-open word buffers cover zero-length arrays without exceptions. -/
theorem outside_of_disjoint {a len b size x : ℕ}
    (h : Disjoint (Set.Ico a (a + len)) (Set.Ico b (b + size)))
    (hx : b ≤ x ∧ x < b + size) : x < a ∨ a + len ≤ x := by
  by_cases ha : x < a
  · exact Or.inl ha
  · right
    by_contra hb
    exact Set.disjoint_left.mp h ⟨by omega, by omega⟩ hx

theorem pointLoaded_pc_update (s : MachineState) (z : ℂ) (pc : ℕ) :
    pointLoaded {s with pc := pc} z = pointLoaded s z := by cases s; rfl

theorem pointLoaded_input (s : MachineState) (z : ℂ) :
    inputValue (pointLoaded s z) = z := by
  apply Complex.ext <;> simp [inputValue, pointLoaded]

theorem pointLoaded_index (s : MachineState) (z : ℂ) (k : ℕ) (hk : k ≠ 5) :
    (pointLoaded s z).indices k = s.indices k := by simp [pointLoaded, hk]

theorem pointLoaded_register (s : MachineState) (z : ℂ) (k : ℕ) (hk : 10 ≤ k) :
    (pointLoaded s z).registers k = s.registers k := by
  simp only [pointLoaded]
  repeat rw [Function.update_of_ne (by omega)]

theorem pointStored_index (s : MachineState) (k : ℕ) (hk : k ≠ 6) :
    (pointStored s).indices k = s.indices k := by simp [pointStored, hk]

theorem pointStored_memory_other (s : MachineState) (a : ℕ)
    (h0 : a ≠ s.indices 6) (h1 : a ≠ s.indices 6 + 1) :
    (pointStored s).memory a = s.memory a := by
  simp only [pointStored, Function.update_of_ne h1, Function.update_of_ne h0]

theorem pointStored_values (s : MachineState) (v : ℂ) (hv : outputValue s = v) :
    (pointStored s).memory (s.indices 6) = v.re ∧
    (pointStored s).memory (s.indices 6 + 1) = v.im := by
  constructor
  · simpa [pointStored, outputValue] using congrArg Complex.re hv
  · simpa [pointStored, outputValue] using congrArg Complex.im hv

structure PointInvariant (N K pb ob : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = K
  one : s.indices 2 = 1
  point : s.indices 5 = pb + 2 * j
  result : s.indices 6 = ob + 2 * j
  counter : s.indices 7 = j
  limit : s.indices 8 = N
  metadata : ∀ k, 9 ≤ k → s.indices k = initial.indices k
  registers : ∀ k, 10 ≤ k → s.registers k = initial.registers k
  values : ∀ i < j,
    s.memory (ob + 2 * i) = (hornerValue c (points i) 0 K).re ∧
    s.memory (ob + 2 * i + 1) = (hornerValue c (points i) 0 K).im
  outside : ∀ a, a < ob ∨ ob + 2 * j ≤ a → s.memory a = initial.memory a

theorem pointInvariant_pc (N K pb ob : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) (pc : ℕ)
    (h : PointInvariant N K pb ob c points initial j s) :
    PointInvariant N K pb ob c points initial j {s with pc := pc} :=
  ⟨h.count, h.one, h.point, h.result, h.counter, h.limit, h.metadata,
    h.registers, h.values, h.outside⟩

theorem pointInvariant_memory (N K pb ob : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState)
    (hj : j ≤ N) (h : PointInvariant N K pb ob c points initial j s)
    (a : ℕ) (ha : a < ob ∨ ob + 2 * N ≤ a) : s.memory a = initial.memory a := by
  exact h.outside a (by omega)

/-- One loop body loads the actual point, invokes the actual fixed Horner
subroutine, then writes its two actual output registers to ordinary memory. -/
theorem point_body (N K pb ob cb : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) (hj : j < N)
    (h : PointInvariant N K pb ob c points initial j s)
    (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k < K, initial.memory (cb + 2 * k) = (c k).re ∧
      initial.memory (cb + 2 * k + 1) = (c k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * K)))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N))) :
    ∃ final : MachineState,
      execute pointEvaluationProgram (14 * K + 16) {s with pc := 6} = some final ∧
      final.pc = 35 ∧
      PointInvariant N K pb ob c points initial (j + 1)
        (countedLoopBump final 7 2 5) := by
  have hCurrent (a : ℕ) (ha : a < ob ∨ ob + 2 * N ≤ a) :
      s.memory a = initial.memory a := pointInvariant_memory _ _ _ _ _ _ _ _ _ (by omega) h a ha
  have hPointRe : s.memory (s.indices 5) = (points j).re := by
    rw [h.point, hCurrent _ (outside_of_disjoint hDisjointP ⟨by omega, by omega⟩)]
    exact (hPoints j hj).1
  have hPointIm : s.memory (s.indices 5 + 1) = (points j).im := by
    rw [h.point, hCurrent _ (outside_of_disjoint hDisjointP ⟨by omega, by omega⟩)]
    exact (hPoints j hj).2
  have hMemory : ∀ k < K, s.memory (cb + 2 * k) = (c k).re ∧
      s.memory (cb + 2 * k + 1) = (c k).im := by
    intro k hk
    rw [hCurrent _ (outside_of_disjoint hDisjointC ⟨by omega, by omega⟩),
      hCurrent _ (outside_of_disjoint hDisjointC ⟨by omega, by omega⟩)]
    exact hCoeffs k hk
  have heLoad : execute pointEvaluationProgram 4 {s with pc := 6} =
      some (pointLoaded s (points j)) := by
    simpa only [pointLoaded_pc_update] using
      point_load_execute {s with pc := 6} (points j) rfl h.one hPointRe hPointIm
  obtain ⟨f, heH, hpH, hvH, hmH, hnH, hoH, hiH, hrH⟩ :=
    horner_in_caller_with_one pointPrefix pointSuffix (.write 6 0 32)
      K cb c (points j) (pointLoaded s (points j)) rfl
      (by simpa [pointLoaded] using h.count)
      (by simpa [pointLoaded] using (h.metadata 15 (by omega)).trans hBase)
      (pointLoaded_input s (points j)) hMemory
  change execute pointEvaluationProgram (14 * K + 8) (pointLoaded s (points j)) = some f at heH
  have hpF : f.pc = 31 := hpH
  have hPtr : f.indices 6 = ob + 2 * j := by
    rw [hiH 6 (by omega), pointLoaded_index _ _ _ (by omega), h.result]
  have hFM : f.memory = s.memory := hmH
  let stored := pointStored f
  let next := countedLoopBump stored 7 2 5
  have heStore : execute pointEvaluationProgram 4 f = some stored :=
    point_store_execute f hpF hoH
  refine ⟨stored, ?_, rfl, ?_⟩
  · have ht : 14 * K + 16 = 4 + (14 * K + 8) + 4 := by omega
    rw [ht, execute_add, execute_add, heLoad, Option.bind_some, heH, Option.bind_some]
    exact heStore
  have hF (k : ℕ) (hk : 5 ≤ k) (hne : k ≠ 5) : f.indices k = s.indices k := by
    rw [hiH k hk, pointLoaded_index _ _ _ hne]
  have hNext (k : ℕ) (hk : k ≠ 7) (hk6 : k ≠ 6) : next.indices k = f.indices k := by
    simp only [next, countedLoopBump, Function.update_of_ne hk]
    exact pointStored_index f k hk6
  have hOther (a : ℕ) (h0 : a ≠ ob + 2 * j) (h1 : a ≠ ob + 2 * j + 1) :
      stored.memory a = s.memory a := by
    rw [pointStored_memory_other f a (by omega) (by omega), hFM]
  have hV := pointStored_values f _ hvH
  rw [hPtr] at hV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNext 0 (by omega) (by omega)]
    exact hnH
  · rw [hNext 2 (by omega) (by omega)]
    exact hoH
  · rw [hNext 5 (by omega) (by omega), hiH 5 (by omega)]
    change s.indices 5 + 2 = _
    rw [h.point]
    omega
  · change Function.update stored.indices 7 (stored.indices 7 + stored.indices 2) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ℕ) ≠ 7)]
    change f.indices 6 + 2 = _
    rw [hPtr]
    omega
  · change stored.indices 7 + stored.indices 2 = j + 1
    rw [pointStored_index _ 7 (by omega), pointStored_index _ 2 (by omega),
      hF 7 (by omega) (by omega), h.counter, hoH]
  · rw [hNext 8 (by omega) (by omega), hF 8 (by omega) (by omega)]
    exact h.limit
  · intro k hk
    rw [hNext k (by omega) (by omega), hF k (by omega) (by omega)]
    exact h.metadata k hk
  · intro k hk
    change f.registers k = initial.registers k
    rw [hrH k (by omega), pointLoaded_register _ _ _ hk]
    exact h.registers k hk
  · intro i hi
    change stored.memory (ob + 2 * i) = (hornerValue c (points i) 0 K).re ∧
      stored.memory (ob + 2 * i + 1) = (hornerValue c (points i) 0 K).im
    by_cases hij : i < j
    · rw [hOther _ (by omega) (by omega), hOther _ (by omega) (by omega)]
      exact h.values i hij
    · have hij : i = j := by omega
      subst i
      exact hV
  · intro a ha
    change stored.memory a = initial.memory a
    rw [hOther a (by omega) (by omega)]
    exact h.outside a (by omega)

/-- The exact outer-loop count includes each actual body, guard and increment. -/
theorem point_loop (N K pb ob cb : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k < K, initial.memory (cb + 2 * k) = (c k).re ∧
      initial.memory (cb + 2 * k + 1) = (c k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * K)))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N)))
    (remaining j : ℕ) (s : MachineState) (hCount : j + remaining = N)
    (hpc : s.pc = 5) (h : PointInvariant N K pb ob c points initial j s) :
    ∃ final : MachineState,
      execute pointEvaluationProgram (remaining * (14 * K + 18) + 1) s = some final ∧
      final.pc = 36 ∧ PointInvariant N K pb ob c points initial N final := by
  induction remaining generalizing j s with
  | zero =>
      have hj : j = N := by omega
      have hc := h.counter
      rw [hj] at hc h
      refine ⟨{s with pc := 36}, ?_, rfl, pointInvariant_pc _ _ _ _ _ _ _ _ _ _ h⟩
      simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix,
        pointSuffix, hpc, hc, h.limit]
  | succ remaining ih =>
      have hj : j < N := by omega
      obtain ⟨row, heBody, hpBody, hiBody⟩ :=
        point_body N K pb ob cb c points initial j s hj h hBase hCoeffs hPoints hDisjointC hDisjointP
      let next := countedLoopBump row 7 2 5
      have heGuard : execute pointEvaluationProgram 1 s = some {s with pc := 6} := by
        simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix,
          pointSuffix, hpc, h.counter, h.limit, hj]
      have heIncrement : execute pointEvaluationProgram 1 row = some next := by
        simp [execute, step, pointEvaluationProgram, embedProgram, pointPrefix,
          pointSuffix, hornerProgram, relocateInstruction, hpBody, next, countedLoopBump]
      obtain ⟨final, he, hp, hi⟩ := ih (j + 1) next (by omega) rfl hiBody
      refine ⟨final, ?_, hp, hi⟩
      have ht : (remaining + 1) * (14 * K + 18) + 1 =
          1 + (14 * K + 16) + 1 + (remaining * (14 * K + 18) + 1) := by ring
      rw [ht, execute_add, execute_add, execute_add, heGuard, Option.bind_some,
        heBody, Option.bind_some, heIncrement, Option.bind_some]
      exact he

theorem pointReady_invariant (N K pb ob : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (hN : initial.indices 0 = N) (hK : initial.indices 16 = K)
    (hPb : initial.indices 5 = pb) (hOb : initial.indices 6 = ob) :
    PointInvariant N K pb ob c points initial 0 (pointReady initial) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pointReady, hK]
  · simp [pointReady]
  · simp [pointReady, hPb]
  · simp [pointReady, hOb]
  · simp [pointReady]
  · simp [pointReady, hN]
  · intro k hk
    simp only [pointReady]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    rfl
  · intro i hi
    omega
  · intro a ha
    rfl

/-- Actual ordinary-memory evaluation of the whole stored point array. The only
writable range is the explicit output buffer; every input word is preserved. -/
theorem pointEvaluationProgram_correct (N K pb ob cb : ℕ) (c points : ℕ → ℂ)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 0 = N) (hK : initial.indices 16 = K)
    (hPb : initial.indices 5 = pb) (hOb : initial.indices 6 = ob)
    (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k < K, initial.memory (cb + 2 * k) = (c k).re ∧
      initial.memory (cb + 2 * k + 1) = (c k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * K)))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N))) :
    ∃ final : MachineState,
      execute pointEvaluationProgram (N * (14 * K + 18) + 6) initial = some final ∧
      Halted pointEvaluationProgram final ∧ final.pc = 36 ∧
      (∀ i < N, final.memory (ob + 2 * i) = (hornerValue c (points i) 0 K).re ∧
        final.memory (ob + 2 * i + 1) = (hornerValue c (points i) 0 K).im) ∧
      (∀ a, a < ob ∨ ob + 2 * N ≤ a → final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico pb (pb + 2 * N), final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico cb (cb + 2 * K), final.memory a = initial.memory a) ∧
      final.indices 0 = K ∧ final.indices 5 = pb + 2 * N ∧
      final.indices 6 = ob + 2 * N ∧ final.indices 8 = N ∧
      (∀ k, 9 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hp, hi⟩ := point_loop N K pb ob cb c points initial hBase
    hCoeffs hPoints hDisjointC hDisjointP N 0 (pointReady initial) (by omega) rfl
    (pointReady_invariant N K pb ob c points initial hN hK hPb hOb)
  refine ⟨final, ?_, ?_, hp, hi.values, hi.outside, ?_, ?_, hi.count,
    hi.point, hi.result, hi.limit, hi.metadata, hi.registers⟩
  · have ht : N * (14 * K + 18) + 6 = 5 + (N * (14 * K + 18) + 1) := by omega
    rw [ht, execute_add, point_setup_execute initial hpc, Option.bind_some]
    exact he
  · simp [Halted, pointEvaluationProgram, embedProgram, pointPrefix, pointSuffix,
      hornerProgram, relocateInstruction, hp]
  · intro a ha
    exact hi.outside a (outside_of_disjoint hDisjointP ha)
  · intro a ha
    exact hi.outside a (outside_of_disjoint hDisjointC ha)

/-- Exact polynomial values in the actual result words, with every source word
and all other memory preserved by the proved execution. -/
theorem pointEvaluationProgram_eval (N D pb ob cb : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hDegree : p.natDegree ≤ D) (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 0 = N) (hK : initial.indices 16 = D + 1)
    (hPb : initial.indices 5 = pb) (hOb : initial.indices 6 = ob)
    (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k ≤ D, initial.memory (cb + 2 * k) = (p.coeff k).re ∧
      initial.memory (cb + 2 * k + 1) = (p.coeff k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * (D + 1))))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N))) :
    ∃ final : MachineState,
      execute pointEvaluationProgram (N * (14 * (D + 1) + 18) + 6) initial = some final ∧
      Halted pointEvaluationProgram final ∧ final.pc = 36 ∧
      (∀ i < N, final.memory (ob + 2 * i) = (p.eval (points i)).re ∧
        final.memory (ob + 2 * i + 1) = (p.eval (points i)).im) ∧
      (∀ a, a < ob ∨ ob + 2 * N ≤ a → final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico pb (pb + 2 * N), final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico cb (cb + 2 * (D + 1)), final.memory a = initial.memory a) ∧
      final.indices 0 = D + 1 ∧ final.indices 5 = pb + 2 * N ∧
      final.indices 6 = ob + 2 * N ∧ final.indices 8 = N ∧
      (∀ k, 9 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hh, hp, hv, hm, hpm, hcm, h0, h5, h6, h8, hi, hr⟩ :=
    pointEvaluationProgram_correct N (D + 1) pb ob cb p.coeff points initial hpc hN hK hPb hOb hBase
      (by intro k hk; exact hCoeffs k (by omega)) hPoints hDisjointC hDisjointP
  refine ⟨final, he, hh, hp, ?_, hm, hpm, hcm, h0, h5, h6, h8, hi, hr⟩
  intro i hi
  simpa only [hornerValue_eq_eval p (points i) D hDegree] using hv i hi

theorem pointEvaluation_cost (N D : ℕ) :
    N * (14 * (D + 1) + 18) + 6 ≤ 32 * (N * (D + 1)) + 6 := by
  have h : 14 * (D + 1) + 18 ≤ 32 * (D + 1) := by omega
  calc
    N * (14 * (D + 1) + 18) + 6 ≤ N * (32 * (D + 1)) + 6 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left N h) 6
    _ = 32 * (N * (D + 1)) + 6 := by ring

theorem pointEvaluation_cost_affine (N D : ℕ) :
    N * (14 * (D + 1) + 18) + 6 ≤ 38 * (N * (D + 1) + 1) := by
  have h := pointEvaluation_cost N D
  omega

/-- The complete array evaluator embeds with the same exact trace and data
frames. Its replaced final halt is reached, fetched, and not executed. -/
theorem pointEvaluationProgram_in_caller (before after : Program) (stop : Instruction)
    (N K pb ob cb : ℕ) (c points : ℕ → ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 0 = N)
    (hK : initial.indices 16 = K) (hPb : initial.indices 5 = pb)
    (hOb : initial.indices 6 = ob) (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k < K, initial.memory (cb + 2 * k) = (c k).re ∧
      initial.memory (cb + 2 * k + 1) = (c k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * K)))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N))) :
    ∃ final : MachineState,
      execute (embedProgram before pointEvaluationProgram after stop)
        (N * (14 * K + 18) + 6) initial = some final ∧
      (embedProgram before pointEvaluationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 36 ∧
      (∀ i < N, final.memory (ob + 2 * i) = (hornerValue c (points i) 0 K).re ∧
        final.memory (ob + 2 * i + 1) = (hornerValue c (points i) 0 K).im) ∧
      (∀ a, a < ob ∨ ob + 2 * N ≤ a → final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico pb (pb + 2 * N), final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico cb (cb + 2 * K), final.memory a = initial.memory a) ∧
      final.indices 0 = K ∧ final.indices 5 = pb + 2 * N ∧
      final.indices 6 = ob + 2 * N ∧ final.indices 8 = N ∧
      (∀ k, 9 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, hv, hm, hpm, hcm, h0, h5, h6, h8, hi, hr⟩ :=
    pointEvaluationProgram_correct N K pb ob cb c points source rfl hN hK hPb hOb hBase
      hCoeffs hPoints hDisjointC hDisjointP
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, hv, hm, hpm, hcm,
    h0, h5, h6, h8, hi, hr⟩
  · have h := embedProgram_execute before pointEvaluationProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before pointEvaluationProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

/-- Source-facing actual polynomial evaluation at all stored points inside an
arbitrary caller, retaining exact values, disjoint-buffer frames and cost. -/
theorem pointEvaluationProgram_eval_in_caller (before after : Program) (stop : Instruction)
    (N D pb ob cb : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ) (hDegree : p.natDegree ≤ D)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 0 = N) (hK : initial.indices 16 = D + 1)
    (hPb : initial.indices 5 = pb) (hOb : initial.indices 6 = ob)
    (hBase : initial.indices 15 = cb)
    (hCoeffs : ∀ k ≤ D, initial.memory (cb + 2 * k) = (p.coeff k).re ∧
      initial.memory (cb + 2 * k + 1) = (p.coeff k).im)
    (hPoints : ∀ i < N, initial.memory (pb + 2 * i) = (points i).re ∧
      initial.memory (pb + 2 * i + 1) = (points i).im)
    (hDisjointC : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico cb (cb + 2 * (D + 1))))
    (hDisjointP : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico pb (pb + 2 * N))) :
    ∃ final : MachineState,
      execute (embedProgram before pointEvaluationProgram after stop)
        (N * (14 * (D + 1) + 18) + 6) initial = some final ∧
      (embedProgram before pointEvaluationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 36 ∧
      (∀ i < N, final.memory (ob + 2 * i) = (p.eval (points i)).re ∧
        final.memory (ob + 2 * i + 1) = (p.eval (points i)).im) ∧
      (∀ a, a < ob ∨ ob + 2 * N ≤ a → final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico pb (pb + 2 * N), final.memory a = initial.memory a) ∧
      (∀ a ∈ Set.Ico cb (cb + 2 * (D + 1)), final.memory a = initial.memory a) ∧
      final.indices 0 = D + 1 ∧ final.indices 5 = pb + 2 * N ∧
      final.indices 6 = ob + 2 * N ∧ final.indices 8 = N ∧
      (∀ k, 9 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hh, hp, hv, hm, hpm, hcm, h0, h5, h6, h8, hi, hr⟩ :=
    pointEvaluationProgram_in_caller before after stop N (D + 1) pb ob cb p.coeff points initial
      hpc hN hK hPb hOb hBase (by intro k hk; exact hCoeffs k (by omega))
      hPoints hDisjointC hDisjointP
  refine ⟨final, he, hh, hp, ?_, hm, hpm, hcm, h0, h5, h6, h8, hi, hr⟩
  intro i hi
  simpa only [hornerValue_eq_eval p (points i) D hDegree] using hv i hi

end NLAComplexPointEvaluation

end

/-! Actual fixed19-entry squared-complex-modulus argmax scan with halting, memory frame and linear cost. -/

noncomputable section

namespace NLAComplexArgmax

open DeterministicSpectralRegularisation

def score (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem score_nonneg (z : ℂ) : 0 ≤ score z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem score_eq_norm_sq (z : ℂ) : score z = ‖z‖ ^ 2 := by
  simpa only [score, Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm

def bestStep (value : ℕ → ℂ) (k : ℕ) (best : ℕ × ℝ) : ℕ × ℝ :=
  if best.2 < score (value k) then (k, score (value k)) else best

def bestAfter (value : ℕ → ℂ) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | k + 1 => bestStep value k (bestAfter value k)

theorem bestAfter_nonneg (value : ℕ → ℂ) (N : ℕ) : 0 ≤ (bestAfter value N).2 := by
  induction N with
  | zero => exact le_refl _
  | succ N ih =>
    simp only [bestAfter, bestStep]
    split
    · exact score_nonneg _
    · exact ih

theorem bestAfter_spec (value : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    (bestAfter value N).1 < N ∧
      (bestAfter value N).2 = score (value (bestAfter value N).1) ∧
      (∀ k < N, score (value k) ≤ (bestAfter value N).2) ∧
      (∀ k < N, score (value k) = (bestAfter value N).2 → (bestAfter value N).1 ≤ k) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hZero : N = 0
    · subst N
      have h0 := score_nonneg (value 0)
      by_cases hPos : 0 < score (value 0)
      · simp [bestAfter, bestStep, hPos]
      · have hEq : score (value 0) = 0 := le_antisymm (le_of_not_gt hPos) h0
        simp [bestAfter, bestStep, hEq]
    have hNpos : 0 < N := Nat.pos_of_ne_zero hZero
    obtain ⟨hIndex, hValue, hMax, hFirst⟩ := ih hNpos
    by_cases hNew : (bestAfter value N).2 < score (value N)
    · simp only [bestAfter, bestStep, ite_eq_left hNew]
      refine ⟨by omega, trivial, ?_, ?_⟩
      · intro k hk
        by_cases hOld : k < N
        · exact (hMax k hOld).trans hNew.le
        · have hEq : k = N := by omega
          simp only [hEq, le_refl]
      · intro k hk hEqual
        by_cases hOld : k < N
        · have := hMax k hOld
          linarith
        · omega
    · simp only [bestAfter, bestStep, ite_eq_right hNew]
      refine ⟨by omega, hValue, ?_, ?_⟩
      · intro k hk
        by_cases hOld : k < N
        · exact hMax k hOld
        · have hEq : k = N := by omega
          simpa only [hEq] using le_of_not_gt hNew
      · intro k hk hEqual
        by_cases hOld : k < N
        · exact hFirst k hOld hEqual
        · omega

/-- Index inputs 0=N,5=base. Output index4 and real register0. The empty
input returns the specified default (0,0). All needed constants are set here. -/
def argmaxProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 6 0 2,
  .indexLiteral 1 0 3,
  .indexLiteral 4 0 4,
  .indexAdd 3 5 6 5,
  .literal 0 0 6,
  .indexBranchLT 1 0 7 18,
  .read 1 3 8,
  .indexAdd 3 3 2 9,
  .read 2 3 10,
  .indexAdd 3 3 2 11,
  .mul 3 1 1 12,
  .mul 4 2 2 13,
  .add 4 3 4 14,
  .branchLT 0 4 15 17,
  .copy 0 4 16,
  .indexAdd 4 1 6 17,
  .indexAdd 1 1 2 6,
  .halt]

theorem argmaxProgram_length : argmaxProgram.length = 19 := by decide

def loadState (s : MachineState) (z : ℂ) : MachineState :=
  {s with
    pc := 11
    registers := Function.update (Function.update s.registers 1 z.re) 2 z.im
    indices := Function.update s.indices 3 (s.indices 3 + 2)}

def squareState (s : MachineState) : MachineState :=
  {s with
    pc := 14
    registers := Function.update
      (Function.update (Function.update s.registers 3 (s.registers 1 * s.registers 1))
        4 (s.registers 2 * s.registers 2))
      4 (s.registers 1 * s.registers 1 + s.registers 2 * s.registers 2)}

def compareState (s : MachineState) : MachineState :=
  {s with pc := if s.registers 0 < s.registers 4 then 15 else 17}

def rowState (s : MachineState) (z : ℂ) : MachineState := compareState (squareState (loadState s z))

theorem rowState_pc (s : MachineState) (z : ℂ) :
    (rowState s z).pc = if s.registers 0 < score z then 15 else 17 := by
  simp [rowState, compareState, squareState, loadState, score, pow_two]

theorem execute_trans (p : Program) (t u : ℕ) (s a b : MachineState)
    (h : execute p t s = some a) (h' : execute p u a = some b) :
    execute p (t + u) s = some b := by rw [execute_add, h]; exact h'

theorem argmax_row_execute (s : MachineState) (z : ℂ) (hpc : s.pc = 7)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 3) = z.re)
    (hIm : s.memory (s.indices 3 + 1) = z.im) :
    execute argmaxProgram 8 s = some (rowState s z) := by
  have hLoad : execute argmaxProgram 4 s = some (loadState s z) := by
    simp [execute, step, argmaxProgram, hpc, hOne, hRe, hIm, loadState,
      Nat.add_assoc, Function.update_idem]
  have hSquare : execute argmaxProgram 3 (loadState s z) = some (squareState (loadState s z)) := by
    simp [execute, step, argmaxProgram, loadState, squareState]
  have hCompare : execute argmaxProgram 1 (squareState (loadState s z)) = some (rowState s z) := by
    simp [execute, step, argmaxProgram, rowState, compareState, squareState]
  exact execute_trans _ 7 1 s _ _ (execute_trans _ 4 3 s _ _ hLoad hSquare) hCompare

def rowComplete (s : MachineState) (z : ℂ) : MachineState :=
  if s.registers 0 < score z then
    {rowState s z with
      pc := 17
      registers := Function.update (rowState s z).registers 0 (score z)
      indices := Function.update (rowState s z).indices 4 (s.indices 1)}
  else rowState s z

theorem rowComplete_pc (s : MachineState) (z : ℂ) : (rowComplete s z).pc = 17 := by
  by_cases h : s.registers 0 < score z
  · simp [rowComplete, h]
  · simp only [rowComplete, rowState_pc, ite_eq_right h]

theorem rowComplete_frame (s : MachineState) (z : ℂ) :
    (rowComplete s z).memory = s.memory ∧
      (∀ k, k ≠ 3 → k ≠ 4 → (rowComplete s z).indices k = s.indices k) ∧
      (rowComplete s z).indices 3 = s.indices 3 + 2 ∧
      (∀ k, 5 ≤ k → (rowComplete s z).registers k = s.registers k) := by
  unfold rowComplete
  split_ifs <;> dsimp only [rowState, compareState, squareState, loadState]
  all_goals refine ⟨rfl, ?_, ?_, ?_⟩
  all_goals first
    | (solve | intro k hk3 hk4; simp [Function.update_of_ne hk3, Function.update_of_ne hk4])
    | (solve | simp only [Function.update_of_ne (by omega : (3 : ℕ) ≠ 4), Function.update_self])
    | (solve | intro k hk; repeat rw [Function.update_of_ne (by omega)])

theorem rowComplete_best (s : MachineState) (z : ℂ) :
    ((rowComplete s z).indices 4, (rowComplete s z).registers 0) =
      if s.registers 0 < score z then (s.indices 1, score z) else (s.indices 4, s.registers 0) := by
  by_cases h : s.registers 0 < score z <;>
    simp [rowComplete, h, rowState, compareState, squareState, loadState]

def updateState (s : MachineState) : MachineState :=
  {s with
    pc := 17
    registers := Function.update s.registers 0 (s.registers 4)
    indices := Function.update s.indices 4 (s.indices 1 + s.indices 6)}

theorem argmax_update_execute (s : MachineState) (hpc : s.pc = 15) :
    execute argmaxProgram 2 s = some (updateState s) := by
  simp [execute, step, argmaxProgram, hpc, updateState]

theorem argmax_body_execute (s : MachineState) (z : ℂ) (hpc : s.pc = 7)
    (hOne : s.indices 2 = 1) (hZero : s.indices 6 = 0)
    (hRe : s.memory (s.indices 3) = z.re) (hIm : s.memory (s.indices 3 + 1) = z.im) :
    ∃ t : ℕ, execute argmaxProgram t s = some (rowComplete s z) ∧ t ≤ 10 := by
  have hRow := argmax_row_execute s z hpc hOne hRe hIm
  by_cases h : s.registers 0 < score z
  · refine ⟨10, ?_, by omega⟩
    have hRowPc : (rowState s z).pc = 15 := by simp only [rowState_pc, ite_eq_left h]
    have hFinish : updateState (rowState s z) = rowComplete s z := by
      unfold rowComplete
      rw [ite_eq_left h]
      simp [updateState, rowState, compareState, squareState, loadState, hZero, score, pow_two]
    have hUpdate := argmax_update_execute (rowState s z) hRowPc
    rw [hFinish] at hUpdate
    exact execute_trans _ 8 2 s _ _ hRow hUpdate
  · refine ⟨8, ?_, by omega⟩
    simpa only [rowComplete, ite_eq_right h] using hRow

structure ScanInv (B : ℕ) (value : ℕ → ℂ) (memory registers : ℕ → ℝ)
    (i : ℕ) (s : MachineState) : Prop where
  pointer : s.indices 3 = B + 2 * i
  zero : s.indices 6 = 0
  bestIndex : s.indices 4 = (bestAfter value i).1
  bestScore : s.registers 0 = (bestAfter value i).2
  memory_eq : s.memory = memory
  registers_eq : ∀ k, 5 ≤ k → s.registers k = registers k

theorem scanInv_pc (B : ℕ) (value : ℕ → ℂ) (memory registers : ℕ → ℝ)
    (i : ℕ) (s : MachineState) (pc : ℕ) (h : ScanInv B value memory registers i s) :
    ScanInv B value memory registers i {s with pc := pc} :=
  ⟨h.pointer, h.zero, h.bestIndex, h.bestScore, h.memory_eq, h.registers_eq⟩

theorem rowComplete_inv (B : ℕ) (value : ℕ → ℂ) (memory registers : ℕ → ℝ)
    (i : ℕ) (s : MachineState) (hi : s.indices 1 = i)
    (h : ScanInv B value memory registers i s) :
    ScanInv B value memory registers (i + 1) (countedLoopBump (rowComplete s (value i)) 1 2 6) := by
  have hf := rowComplete_frame s (value i)
  have hBest := rowComplete_best s (value i)
  rw [hi, h.bestScore, h.bestIndex] at hBest
  change ((rowComplete s (value i)).indices 4, (rowComplete s (value i)).registers 0) =
    bestAfter value (i + 1) at hBest
  refine ⟨?_, ?_, ?_, ?_, hf.1.trans h.memory_eq, ?_⟩
  · simp only [countedLoopBump, Function.update_of_ne (by omega : (3 : ℕ) ≠ 1), hf.2.2.1, h.pointer]
    omega
  · simpa only [countedLoopBump, Function.update_of_ne (by omega : (6 : ℕ) ≠ 1)] using
      (hf.2.1 6 (by omega) (by omega)).trans h.zero
  · simpa only [countedLoopBump, Function.update_of_ne (by omega : (4 : ℕ) ≠ 1)] using congrArg Prod.fst hBest
  · exact congrArg Prod.snd hBest
  · intro k hk
    exact (hf.2.2.2 k hk).trans (h.registers_eq k hk)

def setupState (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 2 1) 6 0) 1 0) 4 0) 3 (s.indices 5)
    registers := Function.update s.registers 0 0}

theorem argmax_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute argmaxProgram 6 s = some (setupState s) := by
  simp [execute, step, argmaxProgram, hpc, setupState]

theorem argmaxProgram_index_writes : programIndexWritesBelow argmaxProgram 7 := by
  unfold programIndexWritesBelow
  decide

theorem argmaxProgram_keeps_limit : programKeepsIndex argmaxProgram 0 := by
  unfold programKeepsIndex
  decide

theorem argmaxProgram_keeps_base : programKeepsIndex argmaxProgram 5 := by
  unfold programKeepsIndex
  decide

theorem argmaxProgram_executes (N B : ℕ) (value : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = N) (hB : s.indices 5 = B)
    (hMemory : ∀ i < N, s.memory (B + 2 * i) = (value i).re ∧
      s.memory (B + 2 * i + 1) = (value i).im) :
    ∃ (t : ℕ) (u : MachineState), execute argmaxProgram t s = some u ∧ Halted argmaxProgram u ∧
      t ≤ 12 * N + 7 ∧ u.memory = s.memory ∧
      u.indices 4 = (bestAfter value N).1 ∧ u.registers 0 = (bestAfter value N).2 ∧
      u.indices 0 = N ∧ u.indices 5 = B ∧
      (∀ k, 7 ≤ k → u.indices k = s.indices k) ∧
      (∀ k, 5 ≤ k → u.registers k = s.registers k) := by
  let Inv := ScanInv B value s.memory s.registers
  have hBody : ∀ (j : ℕ) (v : MachineState), j < N → v.pc = 6 →
      v.indices 1 = j → v.indices 0 = N → v.indices 2 = 1 → Inv j v →
      ∃ (t : ℕ) (u : MachineState), execute argmaxProgram t {v with pc := 7} = some u ∧
        t ≤ 10 ∧ u.pc = 17 ∧ u.indices 1 = j ∧ u.indices 0 = N ∧ u.indices 2 = 1 ∧
        Inv (j + 1) (countedLoopBump u 1 2 6) := by
    intro j v hj hvpc hvj hvN hvOne hv
    obtain ⟨t, hRun, ht⟩ := argmax_body_execute {v with pc := 7} (value j) rfl hvOne hv.zero
      (by rw [hv.pointer, hv.memory_eq]; exact (hMemory j hj).1)
      (by rw [hv.pointer, hv.memory_eq]; exact (hMemory j hj).2)
    have hf := rowComplete_frame {v with pc := 7} (value j)
    refine ⟨t, rowComplete {v with pc := 7} (value j), hRun, ht, rowComplete_pc _ _,
      (hf.2.1 1 (by omega) (by omega)).trans hvj,
      (hf.2.1 0 (by omega) (by omega)).trans hvN,
      (hf.2.1 2 (by omega) (by omega)).trans hvOne, ?_⟩
    exact rowComplete_inv B value s.memory s.registers j _ hvj (scanInv_pc _ _ _ _ _ v 7 hv)
  let v := setupState s
  have hInv : Inv 0 v := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [v, setupState, hB]
    · simp [v, setupState]
    · simp [v, setupState, bestAfter]
    · simp [v, setupState, bestAfter]
    · intro k hk
      simp [v, setupState, Function.update_of_ne (by omega : k ≠ 0)]
  obtain ⟨t, u, hRun, hExit, _, _, _, hInvFinal, hCost⟩ :=
    countedLoop_execution argmaxProgram 1 0 2 6 7 17 18 N 10 (by decide) (by decide)
      (by decide) (by decide) Inv hBody N 0 v (by omega) rfl
      (by simp [v, setupState]) (by simp [v, setupState, hN]) (by simp [v, setupState]) hInv
  have hTotal : execute argmaxProgram (6 + t) s = some u :=
    execute_trans _ 6 t s v u (argmax_setup_execute s hpc) hRun
  refine ⟨6 + t, u, hTotal, ?_, by omega, hInvFinal.memory_eq,
    hInvFinal.bestIndex, hInvFinal.bestScore, ?_, ?_, ?_, hInvFinal.registers_eq⟩
  · simp [Halted, argmaxProgram, hExit]
  · exact (execute_keeps_index argmaxProgram 0 _ s u argmaxProgram_keeps_limit hTotal).trans hN
  · exact (execute_keeps_index argmaxProgram 5 _ s u argmaxProgram_keeps_base hTotal).trans hB
  · exact execute_keeps_large_indices argmaxProgram 7 _ s u argmaxProgram_index_writes hTotal

/-- A genuine finite scan returns the first actual maximum. The values
are supplied as stored complex data, not through an argmax or norm oracle. -/
theorem argmax_correct (N B : ℕ) (hNpos : 0 < N) (value : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = N) (hB : s.indices 5 = B)
    (hMemory : ∀ i < N, s.memory (B + 2 * i) = (value i).re ∧
      s.memory (B + 2 * i + 1) = (value i).im) :
    ∃ (t : ℕ) (u : MachineState) (j : ℕ), execute argmaxProgram t s = some u ∧
      Halted argmaxProgram u ∧ t ≤ 12 * N + 7 ∧ j < N ∧ u.indices 4 = j ∧
      u.registers 0 = ‖value j‖ ^ 2 ∧ (∀ k < N, ‖value k‖ ≤ ‖value j‖) ∧
      (∀ k < N, ‖value k‖ = ‖value j‖ → j ≤ k) ∧ u.memory = s.memory ∧
      u.indices 0 = N ∧ u.indices 5 = B ∧
      (∀ k, 7 ≤ k → u.indices k = s.indices k) ∧
      (∀ k, 5 ≤ k → u.registers k = s.registers k) := by
  obtain ⟨t, u, hRun, hHalt, hCost, hMem, hIndex, hScore, hLimit, hBase, hIndices, hRegisters⟩ :=
    argmaxProgram_executes N B value s hpc hN hB hMemory
  obtain ⟨hJ, hValue, hMax, hFirst⟩ := bestAfter_spec value N hNpos
  refine ⟨t, u, (bestAfter value N).1, hRun, hHalt, hCost, hJ, hIndex,
    hScore.trans (hValue.trans (score_eq_norm_sq _)), ?_, ?_, hMem, hLimit, hBase, hIndices, hRegisters⟩
  · intro k hk
    have h := hMax k hk
    rw [hValue, score_eq_norm_sq, score_eq_norm_sq] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · intro k hk he
    apply hFirst k hk
    rw [hValue, score_eq_norm_sq, score_eq_norm_sq, he]

/-- The empty case is total and has its explicit default output; it does
not manufacture a maximizing member of an empty input. -/
theorem argmax_empty (B : ℕ) (value : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = 0) (hB : s.indices 5 = B) :
    ∃ (t : ℕ) (u : MachineState), execute argmaxProgram t s = some u ∧
      Halted argmaxProgram u ∧ t ≤ 7 ∧ u.indices 4 = 0 ∧ u.registers 0 = 0 ∧
      u.memory = s.memory := by
  obtain ⟨t, u, hRun, hHalt, hCost, hMem, hIndex, hScore, _⟩ :=
    argmaxProgram_executes 0 B value s hpc hN hB (by omega)
  exact ⟨t, u, hRun, hHalt, by simpa using hCost, hIndex, hScore, hMem⟩

/-- The same fixed argmax is callable after any prefix with arbitrary
continuation. The replacement stop is fetched but not executed or charged. -/
theorem argmax_in_caller (before after : Program) (stop : Instruction)
    (N B : ℕ) (hNpos : 0 < N) (value : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hN : s.indices 0 = N) (hB : s.indices 5 = B)
    (hMemory : ∀ i < N, s.memory (B + 2 * i) = (value i).re ∧
      s.memory (B + 2 * i + 1) = (value i).im) :
    ∃ (t : ℕ) (u : MachineState) (j : ℕ),
      execute (embedProgram before argmaxProgram after stop) t s = some u ∧
      (embedProgram before argmaxProgram after stop)[u.pc]? = some stop ∧
      t ≤ 12 * N + 7 ∧ j < N ∧ u.indices 4 = j ∧ u.registers 0 = ‖value j‖ ^ 2 ∧
      (∀ k < N, ‖value k‖ ≤ ‖value j‖) ∧
      (∀ k < N, ‖value k‖ = ‖value j‖ → j ≤ k) ∧ u.memory = s.memory ∧
      u.indices 0 = N ∧ u.indices 5 = B ∧
      (∀ k, 7 ≤ k → u.indices k = s.indices k) ∧
      (∀ k, 5 ≤ k → u.registers k = s.registers k) := by
  obtain ⟨t, u, j, hRun, hHalt, hCost, hJ, hIndex, hScore, hMax, hFirst, hMem, hLimit, hBase, hIndices, hRegisters⟩ :=
    argmax_correct N B hNpos value {s with pc := 0} rfl hN hB hMemory
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hExec := embedProgram_execute before argmaxProgram after stop t {s with pc := 0} u hRun
  rw [hStart] at hExec
  exact ⟨t, relocateState before.length u, j, hExec,
    embedProgram_halt_target before argmaxProgram after stop u hHalt,
    hCost, hJ, hIndex, hScore, hMax, hFirst, hMem, hLimit, hBase, hIndices, hRegisters⟩

end NLAComplexArgmax

end

/-! Actual field-only Cayley point machine with guarded denominators and exact coordinate outputs. -/

noncomputable section

namespace NLACayleySampleMachine

open DeterministicSpectralRegularisation

def coordinates (s : ℝ) : ℂ := ⟨(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)⟩

theorem coordinates_eq_cayleyArc (s : ℝ) : coordinates s = NLACayleyCircleGrid.cayleyArc s := by
  apply Complex.ext
  · exact (NLACayleyCircleGrid.cayleyArc_re s).symm
  · exact (NLACayleyCircleGrid.cayleyArc_im s).symm

def sampleProgram : Program := [
  .literal 0 1 1,
  .literal 1 2 2,
  .mul 2 7 7 3,
  .add 3 0 2 4,
  .sub 4 0 2 5,
  .div 4 4 3 6,
  .mul 5 1 7 7,
  .div 5 5 3 8,
  .mul 6 12 4 9,
  .mul 8 13 5 10,
  .sub 8 6 8 11,
  .mul 6 12 5 12,
  .mul 9 13 4 13,
  .add 9 6 9 14,
  .halt]

theorem sampleProgram_length : sampleProgram.length = 15 := by decide

def coordinateState (s : MachineState) : MachineState :=
  let x := s.registers 7
  let r := Function.update s.registers 0 1
  let r := Function.update r 1 2
  let r := Function.update r 2 (x * x)
  let r := Function.update r 3 (1 + x * x)
  let r := Function.update r 4 (1 - x * x)
  let r := Function.update r 4 ((1 - x * x) / (1 + x * x))
  let r := Function.update r 5 (2 * x)
  {s with pc := 8, registers := Function.update r 5 ((2 * x) / (1 + x * x))}

def realPartState (s : MachineState) : MachineState :=
  let r := Function.update s.registers 6 (s.registers 12 * s.registers 4)
  let r := Function.update r 8 (s.registers 13 * s.registers 5)
  {s with
    pc := 11
    registers := Function.update r 8
      (s.registers 12 * s.registers 4 - s.registers 13 * s.registers 5)}

def imaginaryPartState (s : MachineState) : MachineState :=
  let r := Function.update s.registers 6 (s.registers 12 * s.registers 5)
  let r := Function.update r 9 (s.registers 13 * s.registers 4)
  {s with
    pc := 14
    registers := Function.update r 9
      (s.registers 12 * s.registers 5 + s.registers 13 * s.registers 4)}

def sampleResult (s : MachineState) : MachineState :=
  imaginaryPartState (realPartState (coordinateState s))

theorem coordinate_execute (s : MachineState) (hpc : s.pc = 0) :
    execute sampleProgram 8 s = some (coordinateState s) := by
  have hDen : 1 + s.registers 7 * s.registers 7 ≠ 0 := by nlinarith [sq_nonneg (s.registers 7)]
  simp [execute, step, sampleProgram, hpc, coordinateState, hDen, Function.update_idem]

theorem realPart_execute (s : MachineState) (hpc : s.pc = 8) :
    execute sampleProgram 3 s = some (realPartState s) := by
  simp [execute, step, sampleProgram, hpc, realPartState, Function.update_idem]

theorem imaginaryPart_execute (s : MachineState) (hpc : s.pc = 11) :
    execute sampleProgram 3 s = some (imaginaryPartState s) := by
  simp [execute, step, sampleProgram, hpc, imaginaryPartState, Function.update_idem]

theorem execute_trans (p : Program) (t u : ℕ) (s a b : MachineState)
    (h : execute p t s = some a) (h' : execute p u a = some b) :
    execute p (t + u) s = some b := by rw [execute_add, h]; exact h'

theorem sample_execute (s : MachineState) (hpc : s.pc = 0) :
    execute sampleProgram 14 s = some (sampleResult s) := by
  exact execute_trans _ 11 3 s _ _
    (execute_trans _ 8 3 s _ _ (coordinate_execute s hpc) (realPart_execute _ rfl))
    (imaginaryPart_execute _ rfl)

theorem sampleResult_values (s : MachineState) (x : ℝ) (orientation : ℂ)
    (hx : s.registers 7 = x) (hRe : s.registers 12 = orientation.re)
    (hIm : s.registers 13 = orientation.im) :
    (sampleResult s).registers 8 = (orientation * coordinates x).re ∧
      (sampleResult s).registers 9 = (orientation * coordinates x).im := by
  simp [sampleResult, imaginaryPartState, realPartState, coordinateState,
    coordinates, hx, hRe, hIm, Complex.mul_re, Complex.mul_im, pow_two]

theorem sampleResult_frame (s : MachineState) :
    (sampleResult s).indices = s.indices ∧ (sampleResult s).memory = s.memory ∧
      (sampleResult s).registers 7 = s.registers 7 ∧
      ∀ k, 10 ≤ k → (sampleResult s).registers k = s.registers k := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [sampleResult, imaginaryPartState, realPartState, coordinateState]
  · intro k hk
    simp only [sampleResult, imaginaryPartState, realPartState, coordinateState]
    repeat rw [Function.update_of_ne (by omega)]

theorem sampleProgram_correct (s : MachineState) (hpc : s.pc = 0) (x : ℝ) (orientation : ℂ)
    (hx : s.registers 7 = x) (hRe : s.registers 12 = orientation.re)
    (hIm : s.registers 13 = orientation.im) :
    ∃ u : MachineState, execute sampleProgram 14 s = some u ∧ Halted sampleProgram u ∧
      u.registers 8 = (orientation * coordinates x).re ∧
      u.registers 9 = (orientation * coordinates x).im ∧
      u.indices = s.indices ∧ u.memory = s.memory ∧ u.registers 7 = s.registers 7 ∧
      (∀ k, 10 ≤ k → u.registers k = s.registers k) := by
  have hf := sampleResult_frame s
  have hv := sampleResult_values s x orientation hx hRe hIm
  exact ⟨sampleResult s, sample_execute s hpc, by simp [Halted, sampleProgram, sampleResult,
    imaginaryPartState], hv.1, hv.2, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

theorem sampleProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) (x : ℝ) (orientation : ℂ)
    (hx : s.registers 7 = x) (hRe : s.registers 12 = orientation.re)
    (hIm : s.registers 13 = orientation.im) :
    ∃ u : MachineState, execute (embedProgram before sampleProgram after stop) 14 s = some u ∧
      (embedProgram before sampleProgram after stop)[u.pc]? = some stop ∧
      u.registers 8 = (orientation * coordinates x).re ∧
      u.registers 9 = (orientation * coordinates x).im ∧
      u.indices = s.indices ∧ u.memory = s.memory ∧ u.registers 7 = s.registers 7 ∧
      (∀ k, 10 ≤ k → u.registers k = s.registers k) := by
  obtain ⟨u, hRun, hHalt, hR, hI, hIndices, hMemory, hX, hRegisters⟩ :=
    sampleProgram_correct {s with pc := 0} rfl x orientation hx hRe hIm
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hExec := embedProgram_execute before sampleProgram after stop 14 {s with pc := 0} u hRun
  rw [hStart] at hExec
  exact ⟨relocateState before.length u, hExec,
    embedProgram_halt_target before sampleProgram after stop u hHalt,
    hR, hI, hIndices, hMemory, hX, hRegisters⟩

theorem sampleProgram_cayley (s : MachineState) (hpc : s.pc = 0) (x : ℝ) (orientation : ℂ)
    (hx : s.registers 7 = x) (hRe : s.registers 12 = orientation.re)
    (hIm : s.registers 13 = orientation.im) :
    ∃ u : MachineState, execute sampleProgram 14 s = some u ∧ Halted sampleProgram u ∧
      u.registers 8 = (orientation * NLACayleyCircleGrid.cayleyArc x).re ∧
      u.registers 9 = (orientation * NLACayleyCircleGrid.cayleyArc x).im ∧
      u.indices = s.indices ∧ u.memory = s.memory ∧ u.registers 7 = s.registers 7 ∧
      (∀ k, 10 ≤ k → u.registers k = s.registers k) := by
  simpa only [coordinates_eq_cayleyArc] using sampleProgram_correct s hpc x orientation hx hRe hIm

theorem sampleProgram_cayley_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) (x : ℝ) (orientation : ℂ)
    (hx : s.registers 7 = x) (hRe : s.registers 12 = orientation.re)
    (hIm : s.registers 13 = orientation.im) :
    ∃ u : MachineState, execute (embedProgram before sampleProgram after stop) 14 s = some u ∧
      (embedProgram before sampleProgram after stop)[u.pc]? = some stop ∧
      u.registers 8 = (orientation * NLACayleyCircleGrid.cayleyArc x).re ∧
      u.registers 9 = (orientation * NLACayleyCircleGrid.cayleyArc x).im ∧
      u.indices = s.indices ∧ u.memory = s.memory ∧ u.registers 7 = s.registers 7 ∧
      (∀ k, 10 ≤ k → u.registers k = s.registers k) := by
  simpa only [coordinates_eq_cayleyArc] using
    sampleProgram_in_caller before after stop s hpc x orientation hx hRe hIm

end NLACayleySampleMachine

end

/-! Actual fixed39-entry inclusive four-arc sample-array machine, complete frames and charged loop cost. -/

noncomputable section

namespace NLACayleyGridMachine

open DeterministicSpectralRegularisation NLACayleySampleMachine

def sampleAt (N : ℕ) (h : ℝ) (k j : ℕ) : ℂ :=
  ((h : ℂ) * Complex.I ^ k) * NLACayleyCircleGrid.cayleyArc ((j : ℝ) / (N : ℝ))

def flatSample (N : ℕ) (h : ℝ) (i : ℕ) : ℂ :=
  sampleAt N h (i / (N + 1)) (i % (N + 1))

def writeSamples (memory : ℕ → ℝ) (B : ℕ) (value : ℕ → ℂ) : ℕ → ℕ → ℝ
  | 0 => memory
  | k + 1 => Function.update
      (Function.update (writeSamples memory B value k) (B + 2 * k) (value k).re)
      (B + 2 * k + 1) (value k).im

theorem writeSamples_values (memory : ℕ → ℝ) (B : ℕ) (value : ℕ → ℂ)
    (N i : ℕ) (hi : i < N) :
    writeSamples memory B value N (B + 2 * i) = (value i).re ∧
      writeSamples memory B value N (B + 2 * i + 1) = (value i).im := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : i = N
    · subst i
      simp [writeSamples]
    · have hiN : i < N := by omega
      obtain ⟨hRe, hIm⟩ := ih hiN
      constructor
      · rw [writeSamples, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hRe
      · rw [writeSamples, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hIm

theorem writeSamples_outside (memory : ℕ → ℝ) (B : ℕ) (value : ℕ → ℂ) (N a : ℕ)
    (ha : a < B ∨ B + 2 * N ≤ a) : writeSamples memory B value N a = memory a := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [writeSamples, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

def gridPrefix : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 6 0 2,
  .indexLiteral 4 0 3,
  .indexLiteral 7 4 4,
  .indexAdd 8 0 2 5,
  .indexAdd 3 5 6 6,
  .indexToReal 11 0 7,
  .copy 12 10 8,
  .literal 13 0 9,
  .literal 14 0 10,
  .indexBranchLT 4 7 11 38,
  .indexLiteral 1 0 12,
  .indexBranchLT 1 8 13 34,
  .indexToReal 7 1 14,
  .div 7 7 11 15]

def gridSuffix : Program := [
  .indexAdd 3 3 2 31,
  .write 3 9 32,
  .indexAdd 3 3 2 33,
  .indexAdd 1 1 2 12,
  .copy 0 12 35,
  .sub 12 14 13 36,
  .copy 13 0 37,
  .indexAdd 4 4 2 10,
  .halt]

def gridProgram : Program := embedProgram gridPrefix sampleProgram gridSuffix (.write 3 8 30)

theorem gridPrefix_length : gridPrefix.length = 15 := by decide

theorem gridProgram_length : gridProgram.length = 39 := by decide

theorem gridProgram_index_writes : programIndexWritesBelow gridProgram 9 := by
  unfold programIndexWritesBelow
  decide

theorem gridProgram_keeps_mesh : programKeepsIndex gridProgram 0 := by
  unfold programKeepsIndex
  decide

theorem gridProgram_keeps_base : programKeepsIndex gridProgram 5 := by
  unfold programKeepsIndex
  decide

def parameterState (s : MachineState) (N j : ℕ) : MachineState :=
  {s with pc := 15, registers := Function.update s.registers 7 ((j : ℝ) / (N : ℝ))}

theorem parameter_execute (s : MachineState) (N j : ℕ) (hN : 0 < N)
    (hpc : s.pc = 13) (hj : s.indices 1 = j) (hReal : s.registers 11 = (N : ℝ)) :
    execute gridProgram 2 s = some (parameterState s N j) := by
  have hNZ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [execute, step, gridProgram, gridPrefix, gridSuffix, embedProgram,
    sampleProgram, relocateInstruction, hpc, hj, hReal, hNZ, parameterState, Function.update_idem]

theorem sample_execute_in_grid (s : MachineState) (hpc : s.pc = 15) :
    execute gridProgram 14 s = some (relocateState 15 (sampleResult {s with pc := 0})) := by
  have hStart : relocateState gridPrefix.length {s with pc := 0} = s := by
    change {s with pc := gridPrefix.length + 0} = s
    rw [gridPrefix_length, Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute gridPrefix sampleProgram gridSuffix (.write 3 8 30)
    14 {s with pc := 0} (sampleResult {s with pc := 0}) (sample_execute _ rfl)
  rw [hStart] at hRun
  simpa only [gridProgram, gridPrefix_length] using hRun

def pairStoreState (s : MachineState) : MachineState :=
  {s with
    pc := 33
    memory := Function.update (Function.update s.memory (s.indices 3) (s.registers 8))
      (s.indices 3 + 1) (s.registers 9)
    indices := Function.update s.indices 3 (s.indices 3 + 2)}

theorem pairStore_execute (s : MachineState) (hpc : s.pc = 29) (hOne : s.indices 2 = 1) :
    execute gridProgram 4 s = some (pairStoreState s) := by
  simp [execute, step, gridProgram, gridPrefix, gridSuffix, embedProgram, sampleProgram,
    relocateInstruction, hpc, hOne, pairStoreState, Nat.add_assoc, Function.update_idem]

theorem flatSample_eq (N : ℕ) (h : ℝ) (k j : ℕ) (hj : j < N + 1) :
    flatSample N h (k * (N + 1) + j) = sampleAt N h k j := by
  simp [flatSample, Nat.add_div, Nat.add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj,
    show ¬N < j by omega]

structure GridFrame (N B : ℕ) (h : ℝ) (k : ℕ) (s : MachineState) : Prop where
  mesh : s.indices 0 = N
  base : s.indices 5 = B
  one : s.indices 2 = 1
  zero : s.indices 6 = 0
  outer : s.indices 4 = k
  four : s.indices 7 = 4
  width : s.indices 8 = N + 1
  meshReal : s.registers 11 = (N : ℝ)
  radius : s.registers 10 = h
  orientationRe : s.registers 12 = ((h : ℂ) * Complex.I ^ k).re
  orientationIm : s.registers 13 = ((h : ℂ) * Complex.I ^ k).im
  realZero : s.registers 14 = 0

theorem GridFrame.transfer {N B : ℕ} {h : ℝ} {k : ℕ} {s u : MachineState}
    (hs : GridFrame N B h k s)
    (hi : ∀ r, r ≠ 1 → r ≠ 3 → u.indices r = s.indices r)
    (hr : ∀ r, 10 ≤ r → u.registers r = s.registers r) : GridFrame N B h k u := by
  constructor <;> first
  | exact (hi _ (by decide) (by decide)).trans hs.mesh
  | exact (hi _ (by decide) (by decide)).trans hs.base
  | exact (hi _ (by decide) (by decide)).trans hs.one
  | exact (hi _ (by decide) (by decide)).trans hs.zero
  | exact (hi _ (by decide) (by decide)).trans hs.outer
  | exact (hi _ (by decide) (by decide)).trans hs.four
  | exact (hi _ (by decide) (by decide)).trans hs.width
  | exact (hr _ (by decide)).trans hs.meshReal
  | exact (hr _ (by decide)).trans hs.radius
  | exact (hr _ (by decide)).trans hs.orientationRe
  | exact (hr _ (by decide)).trans hs.orientationIm
  | exact (hr _ (by decide)).trans hs.realZero

def evaluatedState (s : MachineState) (N j : ℕ) : MachineState :=
  relocateState 15 (sampleResult {parameterState s N j with pc := 0})

theorem evaluatedState_frame (s : MachineState) (N j : ℕ) :
    (evaluatedState s N j).indices = s.indices ∧
      (evaluatedState s N j).memory = s.memory ∧
      ∀ r, 10 ≤ r → (evaluatedState s N j).registers r = s.registers r := by
  have hf := sampleResult_frame {parameterState s N j with pc := 0}
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro r hr
  exact (hf.2.2.2 r hr).trans (by simp [parameterState, Function.update_of_ne (by omega : r ≠ 7)])

theorem evaluatedState_values {N B k : ℕ} {h : ℝ} (s : MachineState) (j : ℕ)
    (hf : GridFrame N B h k s) :
    (evaluatedState s N j).registers 8 = (sampleAt N h k j).re ∧
      (evaluatedState s N j).registers 9 = (sampleAt N h k j).im := by
  simpa only [evaluatedState, relocateState, coordinates_eq_cayleyArc, sampleAt] using
    sampleResult_values {parameterState s N j with pc := 0} ((j : ℝ) / (N : ℝ))
      ((h : ℂ) * Complex.I ^ k) (by simp [parameterState]) hf.orientationRe hf.orientationIm

def roundState (s : MachineState) (N j : ℕ) : MachineState :=
  pairStoreState (evaluatedState s N j)

theorem round_execute {N B k : ℕ} {h : ℝ} (s : MachineState) (j : ℕ)
    (hN : 0 < N) (hpc : s.pc = 13) (hj : s.indices 1 = j)
    (hf : GridFrame N B h k s) : execute gridProgram 20 s = some (roundState s N j) := by
  have h1 := parameter_execute s N j hN hpc hj hf.meshReal
  have h2 := sample_execute_in_grid (parameterState s N j) rfl
  have hE := evaluatedState_frame s N j
  have h3 := pairStore_execute (evaluatedState s N j) rfl (hE.1 ▸ hf.one)
  exact execute_trans _ 16 4 s _ _ (execute_trans _ 2 14 s _ _ h1 h2) h3

theorem roundState_frame {N B k : ℕ} {h : ℝ} (s : MachineState) (j : ℕ)
    (hf : GridFrame N B h k s) : GridFrame N B h k (roundState s N j) ∧
      (roundState s N j).indices 3 = s.indices 3 + 2 ∧
      (∀ r, r ≠ 3 → (roundState s N j).indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → (roundState s N j).registers r = s.registers r) := by
  have he := evaluatedState_frame s N j
  have hi : ∀ r, r ≠ 3 → (roundState s N j).indices r = s.indices r := by
    intro r hr
    simp only [roundState, pairStoreState, Function.update_of_ne hr, he.1]
  have hr : ∀ r, 10 ≤ r → (roundState s N j).registers r = s.registers r := he.2.2
  exact ⟨hf.transfer (fun r _ hr => hi r hr) hr, by simp [roundState, pairStoreState, he.1], hi, hr⟩

def InnerInv (N B : ℕ) (h : ℝ) (k : ℕ) (memory : ℕ → ℝ) (registers : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop :=
  GridFrame N B h k s ∧ s.indices 3 = B + 2 * (k * (N + 1) + j) ∧
    s.memory = writeSamples memory B (flatSample N h) (k * (N + 1) + j) ∧
    ∀ r, 15 ≤ r → s.registers r = registers r

theorem innerInv_pc {N B k j : ℕ} {h : ℝ} {memory registers : ℕ → ℝ}
    {s : MachineState} (hs : InnerInv N B h k memory registers j s) (pc : ℕ) :
    InnerInv N B h k memory registers j {s with pc := pc} := by
  exact ⟨hs.1.transfer (by intros; rfl) (by intros; rfl), hs.2⟩

theorem inner_round_invariant {N B k j : ℕ} {h : ℝ} {memory registers : ℕ → ℝ}
    (s : MachineState) (hj : j < N + 1) (hs : InnerInv N B h k memory registers j s) :
    InnerInv N B h k memory registers (j + 1)
      (countedLoopBump (roundState s N j) 1 2 12) := by
  have hf := roundState_frame s j hs.1
  have hv := evaluatedState_values s j hs.1
  have he := evaluatedState_frame s N j
  refine ⟨hf.1.transfer ?_ ?_, ?_, ?_, ?_⟩
  · intro r h1 h3
    simp [countedLoopBump, Function.update_of_ne h1]
  · intro r hr
    rfl
  · simp only [countedLoopBump, Function.update_of_ne (by decide : 3 ≠ 1), hf.2.1, hs.2.1]
    omega
  · change (roundState s N j).memory = _
    simp only [roundState, pairStoreState, he.2.1, he.1, hs.2.1, hv.1, hv.2,
      hs.2.2.1, ← flatSample_eq N h k j hj]
    rfl
  · intro r hr
    exact (hf.2.2.2 r (by omega)).trans (hs.2.2.2 r hr)

theorem inner_loop {N B k : ℕ} {h : ℝ} {memory registers : ℕ → ℝ}
    (s : MachineState) (hN : 0 < N) (hpc : s.pc = 12) (hj : s.indices 1 = 0)
    (hs : InnerInv N B h k memory registers 0 s) :
    ∃ t u, execute gridProgram t s = some u ∧ t ≤ 22 * (N + 1) + 1 ∧
      u.pc = 34 ∧ InnerInv N B h k memory registers (N + 1) u := by
  obtain ⟨t, u, he, hpcu, hju, hlim, hone, hu, ht⟩ := countedLoop_execution
    gridProgram 1 8 2 12 13 33 34 (N + 1) 20 (by decide) (by decide)
    (by decide) (by decide) (InnerInv N B h k memory registers)
    (fun j v hj hvpc hvj hvlim hvone hv => by
      refine ⟨20, roundState {v with pc := 13} N j, ?_, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact round_execute _ j hN rfl hvj ((innerInv_pc hv 13).1)
      · exact ((roundState_frame _ j ((innerInv_pc hv 13).1)).2.2.1 1 (by decide)).trans hvj
      · exact ((roundState_frame _ j ((innerInv_pc hv 13).1)).2.2.1 8 (by decide)).trans hvlim
      · exact ((roundState_frame _ j ((innerInv_pc hv 13).1)).2.2.1 2 (by decide)).trans hvone
      · exact inner_round_invariant _ hj (innerInv_pc hv 13))
    (N + 1) 0 s (by omega) hpc hj hs.1.width hs.1.one hs
  exact ⟨t, u, he, by omega, hpcu, innerInv_pc hu u.pc⟩

def rotationState (s : MachineState) : MachineState :=
  {s with
    pc := 37
    registers := Function.update (Function.update (Function.update s.registers 0
      (s.registers 12)) 12 (s.registers 14 - s.registers 13)) 13 (s.registers 12)}

theorem rotation_execute (s : MachineState) (hpc : s.pc = 34) :
    execute gridProgram 3 s = some (rotationState s) := by
  simp [execute, step, gridProgram, gridPrefix, gridSuffix, embedProgram, sampleProgram,
    relocateInstruction, hpc, rotationState]

theorem rotation_frame {N B k : ℕ} {h : ℝ} (s : MachineState)
    (hs : GridFrame N B h k s) :
    GridFrame N B h (k + 1) (countedLoopBump (rotationState s) 4 2 10) := by
  constructor
  · simpa [countedLoopBump, rotationState] using hs.mesh
  · simpa [countedLoopBump, rotationState] using hs.base
  · simpa [countedLoopBump, rotationState] using hs.one
  · simpa [countedLoopBump, rotationState] using hs.zero
  · simp [countedLoopBump, rotationState, hs.outer, hs.one]
  · simpa [countedLoopBump, rotationState] using hs.four
  · simpa [countedLoopBump, rotationState] using hs.width
  · simpa [countedLoopBump, rotationState] using hs.meshReal
  · simpa [countedLoopBump, rotationState] using hs.radius
  · simp [countedLoopBump, rotationState, hs.realZero, hs.orientationIm, pow_succ,
      Complex.mul_re, Complex.mul_im]
  · simp [countedLoopBump, rotationState, hs.orientationRe, pow_succ,
      Complex.mul_re, Complex.mul_im]
  · simpa [countedLoopBump, rotationState] using hs.realZero

def OuterInv (N B : ℕ) (h : ℝ) (memory registers : ℕ → ℝ) (k : ℕ)
    (s : MachineState) : Prop := InnerInv N B h k memory registers 0 s

theorem outer_body {N B k : ℕ} {h : ℝ} {memory registers : ℕ → ℝ}
    (s : MachineState) (hN : 0 < N) (hpc : s.pc = 11)
    (hs : OuterInv N B h memory registers k s) :
    ∃ t u, execute gridProgram t s = some u ∧ t ≤ 22 * (N + 1) + 5 ∧
      u.pc = 37 ∧ u.indices 4 = k ∧ u.indices 7 = 4 ∧ u.indices 2 = 1 ∧
      OuterInv N B h memory registers (k + 1) (countedLoopBump u 4 2 10) := by
  let v : MachineState := {s with pc := 12, indices := Function.update s.indices 1 0}
  have hStart : execute gridProgram 1 s = some v := by
    simp [execute, step, gridProgram, gridPrefix, gridSuffix, embedProgram, sampleProgram,
      relocateInstruction, hpc, v]
  have hv : InnerInv N B h k memory registers 0 v := by
    refine ⟨hs.1.transfer ?_ (by intros; rfl), ?_, hs.2.2.1, hs.2.2.2⟩
    · intros r h1 h3; simp [v, Function.update_of_ne h1]
    · simpa [v] using hs.2.1
  obtain ⟨t, w, he, ht, hpcw, hw⟩ := inner_loop v hN rfl (by simp [v]) hv
  have hRot := rotation_execute w hpcw
  refine ⟨1 + t + 3, rotationState w,
    execute_trans _ (1 + t) 3 s _ _ (execute_trans _ 1 t s _ _ hStart he) hRot,
    by omega, rfl, hw.1.outer, hw.1.four, hw.1.one, ?_⟩
  refine ⟨rotation_frame w hw.1, ?_, ?_, ?_⟩
  · change w.indices 3 = _
    rw [hw.2.1]
    congr 1
    ring
  · change w.memory = _
    rw [hw.2.2.1]
    congr 1
    ring
  · intro r hr
    have hn0 : r ≠ 0 := by omega
    have hn12 : r ≠ 12 := by omega
    have hn13 : r ≠ 13 := by omega
    simpa [countedLoopBump, rotationState, Function.update_of_ne hn0,
      Function.update_of_ne hn12, Function.update_of_ne hn13] using hw.2.2.2 r hr

def setupState (s : MachineState) (N B : ℕ) (h : ℝ) : MachineState :=
  let ix := Function.update s.indices 2 1
  let ix := Function.update ix 6 0
  let ix := Function.update ix 4 0
  let ix := Function.update ix 7 4
  let ix := Function.update ix 8 (N + 1)
  let ix := Function.update ix 3 B
  let re := Function.update s.registers 11 (N : ℝ)
  let re := Function.update re 12 h
  let re := Function.update re 13 0
  {s with pc := 10, indices := ix, registers := Function.update re 14 0}

theorem setup_execute (s : MachineState) (N B : ℕ) (h : ℝ)
    (hpc : s.pc = 0) (hMesh : s.indices 0 = N) (hBase : s.indices 5 = B)
    (hRadius : s.registers 10 = h) :
    execute gridProgram 10 s = some (setupState s N B h) := by
  simp [execute, step, gridProgram, gridPrefix, gridSuffix, embedProgram, sampleProgram,
    relocateInstruction, hpc, hMesh, hBase, hRadius, setupState]

theorem setup_invariant (s : MachineState) (N B : ℕ) (h : ℝ)
    (hMesh : s.indices 0 = N) (hBase : s.indices 5 = B) (hRadius : s.registers 10 = h) :
    OuterInv N B h s.memory s.registers 0 (setupState s N B h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> simp [setupState, hMesh, hBase, hRadius]
  · simp [setupState]
  · simp [setupState, writeSamples]
  · intro r hr
    simp only [setupState]
    repeat rw [Function.update_of_ne (by omega)]

theorem grid_run (s : MachineState) (N B : ℕ) (h : ℝ) (hN : 0 < N)
    (hpc : s.pc = 0) (hMesh : s.indices 0 = N) (hBase : s.indices 5 = B)
    (hRadius : s.registers 10 = h) :
    ∃ t u, execute gridProgram t s = some u ∧ t ≤ 88 * (N + 1) + 39 ∧
      Halted gridProgram u ∧ u.indices 0 = N ∧ u.indices 5 = B ∧
      u.indices 3 = B + 8 * (N + 1) ∧
      u.memory = writeSamples s.memory B (flatSample N h) (4 * (N + 1)) ∧
      (∀ r, 9 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  have hStart := setup_execute s N B h hpc hMesh hBase hRadius
  have hInv := setup_invariant s N B h hMesh hBase hRadius
  obtain ⟨t, u, he, hpcu, hku, hlim, hone, hu, ht⟩ := countedLoop_execution
    gridProgram 4 7 2 10 11 37 38 4 (22 * (N + 1) + 5) (by decide) (by decide)
    (by decide) (by decide) (OuterInv N B h s.memory s.registers)
    (fun k v hk hvpc hvk hvlim hvone hv =>
      outer_body {v with pc := 11} hN rfl (innerInv_pc hv 11))
    4 0 (setupState s N B h) (by omega) rfl hInv.1.outer hInv.1.four hInv.1.one hInv
  have hAll : execute gridProgram (10 + t) s = some u := execute_trans _ 10 t s _ _ hStart he
  have hFinal : OuterInv N B h s.memory s.registers 4 u := innerInv_pc hu u.pc
  refine ⟨10 + t, u, hAll, by omega, ?_, hFinal.1.mesh, hFinal.1.base, ?_, ?_, ?_,
    hFinal.2.2.2⟩
  · simp [Halted, gridProgram, gridPrefix, gridSuffix, embedProgram, sampleProgram, hpcu]
  · rw [hFinal.2.1]
    ring
  · simpa only [Nat.add_zero] using hFinal.2.2.1
  · exact execute_keeps_large_indices gridProgram 9 (10 + t) s u gridProgram_index_writes hAll

theorem grid_correct (s : MachineState) (N B : ℕ) (h : ℝ) (hN : 0 < N)
    (hpc : s.pc = 0) (hMesh : s.indices 0 = N) (hBase : s.indices 5 = B)
    (hRadius : s.registers 10 = h) :
    ∃ t u, execute gridProgram t s = some u ∧ t ≤ 88 * (N + 1) + 39 ∧
      Halted gridProgram u ∧ u.indices 0 = N ∧ u.indices 5 = B ∧
      u.indices 3 = B + 8 * (N + 1) ∧
      (∀ k j, k < 4 → j ≤ N →
        u.memory (B + 2 * (k * (N + 1) + j)) = (sampleAt N h k j).re ∧
        u.memory (B + 2 * (k * (N + 1) + j) + 1) = (sampleAt N h k j).im) ∧
      (∀ a, a < B ∨ B + 8 * (N + 1) ≤ a → u.memory a = s.memory a) ∧
      (∀ r, 9 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, ht, hh, h0, h5, h3, hm, hi, hr⟩ :=
    grid_run s N B h hN hpc hMesh hBase hRadius
  refine ⟨t, u, he, ht, hh, h0, h5, h3, ?_, ?_, hi, hr⟩
  · intro k j hk hj
    rw [hm]
    have hIndex : k * (N + 1) + j < 4 * (N + 1) := by nlinarith
    simpa only [flatSample_eq N h k j (by omega)] using
      writeSamples_values s.memory B (flatSample N h) (4 * (N + 1))
        (k * (N + 1) + j) hIndex
  · intro a ha
    rw [hm]
    apply writeSamples_outside
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by omega)

theorem grid_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (N B : ℕ) (h : ℝ) (hN : 0 < N)
    (hpc : s.pc = before.length) (hMesh : s.indices 0 = N) (hBase : s.indices 5 = B)
    (hRadius : s.registers 10 = h) :
    ∃ t u, execute (embedProgram before gridProgram after stop) t s = some u ∧
      t ≤ 88 * (N + 1) + 39 ∧
      (embedProgram before gridProgram after stop)[u.pc]? = some stop ∧
      u.indices 0 = N ∧ u.indices 5 = B ∧ u.indices 3 = B + 8 * (N + 1) ∧
      u.memory = writeSamples s.memory B (flatSample N h) (4 * (N + 1)) ∧
      (∀ r, 9 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, ht, hh, h0, h5, h3, hm, hi, hr⟩ :=
    grid_run {s with pc := 0} N B h hN rfl hMesh hBase hRadius
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before gridProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, hRun, ht,
    embedProgram_halt_target before gridProgram after stop u hh, h0, h5, h3, hm, hi, hr⟩

end NLACayleyGridMachine

end

/-! Exact rectangular small determinants, adjugate resolvent eigenvectors and original-coordinate pairing. -/

noncomputable section

namespace NLAResolventVectorAlgebra

open Matrix
open scoped BigOperators ComplexConjugate

def resolvent {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (z - eigenvals i)⁻¹)

def interaction {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ) :
    Matrix (Fin s) (Fin r) ℂ := Sᴴ * resolvent eigenvals z * Q

def rightSmall {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 - F * interaction eigenvals z Q S

def leftSmall {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  1 - interaction eigenvals z Q S * F

def adjugateColumn {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) :
    Matrix (Fin r) (Fin 1) ℂ := fun i _ => A.adjugate i j

def adjugateRow {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    Matrix (Fin 1) (Fin r) ℂ := fun _ j => A.adjugate i j

theorem resolvent_right_inverse {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals) * resolvent eigenvals z = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [resolvent, Matrix.mul_diagonal, sub_ne_zero.mpr (hAway i)]
  · simp [resolvent, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij, hij]

theorem resolvent_left_inverse {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) :
    resolvent eigenvals z * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals) = 1 := by
  exact mul_eq_one_comm.1 (resolvent_right_inverse eigenvals z hAway)

theorem diagonal_mul_resolvent {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) :
    Matrix.diagonal eigenvals * resolvent eigenvals z = z • resolvent eigenvals z - 1 := by
  have h := resolvent_right_inverse eigenvals z hAway
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm

theorem resolvent_mul_diagonal {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) :
    resolvent eigenvals z * Matrix.diagonal eigenvals = z • resolvent eigenvals z - 1 := by
  have h := resolvent_left_inverse eigenvals z hAway
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm

theorem small_determinants_equal {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) :
    (rightSmall eigenvals z Q F S).det = (leftSmall eigenvals z Q F S).det :=
  Matrix.det_one_sub_mul_comm F (interaction eigenvals z Q S)

theorem adjugateColumn_kernel {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hdet : A.det = 0) (j : Fin r) : A * adjugateColumn A j = 0 := by
  ext i k
  have h := congrArg (fun B : Matrix (Fin r) (Fin r) ℂ => B i j) (Matrix.mul_adjugate A)
  simpa [adjugateColumn, Matrix.mul_apply, hdet] using h

theorem adjugateRow_kernel {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hdet : A.det = 0) (i : Fin r) : adjugateRow A i * A = 0 := by
  ext k j
  have h := congrArg (fun B : Matrix (Fin r) (Fin r) ℂ => B i j) (Matrix.adjugate_mul A)
  simpa [adjugateRow, Matrix.mul_apply, hdet] using h

theorem adjugateColumn_ne_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (i j : Fin r) (hEntry : A.adjugate i j ≠ 0) : adjugateColumn A j ≠ 0 := by
  intro h
  exact hEntry (congrArg (fun B : Matrix (Fin r) (Fin 1) ℂ => B i 0) h)

theorem adjugateRow_ne_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (i j : Fin r) (hEntry : A.adjugate i j ≠ 0) : adjugateRow A i ≠ 0 := by
  intro h
  exact hEntry (congrArg (fun B : Matrix (Fin 1) (Fin r) ℂ => B 0 j) h)

theorem right_small_times_column {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (c : Matrix (Fin r) (Fin 1) ℂ) :
    rightSmall eigenvals z Q F S * c = c - F * (Sᴴ * (resolvent eigenvals z * Q * c)) := by
  simp only [rightSmall, interaction, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem row_times_left_small {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ) :
    d * leftSmall eigenvals z Q F S = d - (d * Sᴴ * resolvent eigenvals z) * Q * F := by
  simp only [leftSmall, interaction, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

theorem right_resolvent_vector_ne_zero {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (c : Matrix (Fin r) (Fin 1) ℂ)
    (hc : c ≠ 0) (hKernel : rightSmall eigenvals z Q F S * c = 0) :
    resolvent eigenvals z * Q * c ≠ 0 := by
  intro h
  rw [right_small_times_column, h, Matrix.mul_zero, Matrix.mul_zero, sub_zero] at hKernel
  exact hc hKernel

theorem left_resolvent_vector_ne_zero {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ)
    (hd : d ≠ 0) (hKernel : d * leftSmall eigenvals z Q F S = 0) :
    d * Sᴴ * resolvent eigenvals z ≠ 0 := by
  intro h
  rw [row_times_left_small, h, Matrix.zero_mul, Matrix.zero_mul, sub_zero] at hKernel
  exact hd hKernel

theorem right_resolvent_eigenvector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (c : Matrix (Fin r) (Fin 1) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) (hKernel : rightSmall eigenvals z Q F S * c = 0) :
    (Matrix.diagonal eigenvals + Q * F * Sᴴ) * (resolvent eigenvals z * Q * c) =
      z • (resolvent eigenvals z * Q * c) := by
  have hNull : c = F * (Sᴴ * (resolvent eigenvals z * Q * c)) := by
    rw [right_small_times_column] at hKernel
    exact sub_eq_zero.mp hKernel
  calc
    (Matrix.diagonal eigenvals + Q * F * Sᴴ) * (resolvent eigenvals z * Q * c) =
        (z • resolvent eigenvals z - 1) * Q * c + Q * (F * (Sᴴ * (resolvent eigenvals z * Q * c))) := by
      rw [Matrix.add_mul]
      simp only [← Matrix.mul_assoc]
      rw [diagonal_mul_resolvent eigenvals z hAway]
    _ = z • (resolvent eigenvals z * Q * c) := by
      rw [← hNull]
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      abel

theorem left_resolvent_eigenvector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) (hKernel : d * leftSmall eigenvals z Q F S = 0) :
    (d * Sᴴ * resolvent eigenvals z) * (Matrix.diagonal eigenvals + Q * F * Sᴴ) =
      z • (d * Sᴴ * resolvent eigenvals z) := by
  have hNull : d = (d * Sᴴ * resolvent eigenvals z) * Q * F := by
    rw [row_times_left_small] at hKernel
    exact sub_eq_zero.mp hKernel
  calc
    (d * Sᴴ * resolvent eigenvals z) * (Matrix.diagonal eigenvals + Q * F * Sᴴ) =
        d * Sᴴ * (z • resolvent eigenvals z - 1) +
          ((d * Sᴴ * resolvent eigenvals z) * Q * F) * Sᴴ := by
      rw [Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      rw [resolvent_mul_diagonal eigenvals z hAway]
    _ = z • (d * Sᴴ * resolvent eigenvals z) := by
      rw [← hNull]
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      abel

theorem resolvent_denominator_det_ne_zero {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals).det ≠ 0 := by
  have hDiagonal : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals =
      Matrix.diagonal (fun i => z - eigenvals i) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hDiagonal, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hAway i))

/-- Exact determinant quotient identity, kept in multiplied form to expose
the nonzero reference denominator separately. -/
theorem characteristic_factorisation {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hAway : ∀ i, z ≠ eigenvals i) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.diagonal eigenvals + Q * F * Sᴴ)).det =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals).det *
        (rightSmall eigenvals z Q F S).det := by
  let D := z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals
  have hDR : D * resolvent eigenvals z = 1 := resolvent_right_inverse eigenvals z hAway
  have hFactor : D * (1 - (resolvent eigenvals z * Q) * (F * Sᴴ)) =
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.diagonal eigenvals + Q * F * Sᴴ) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hDR, Matrix.one_mul]
    dsimp only [D]
    abel
  have hSmall : (1 - (resolvent eigenvals z * Q) * (F * Sᴴ)).det =
      (rightSmall eigenvals z Q F S).det := by
    simpa only [rightSmall, interaction, Matrix.mul_assoc] using
      Matrix.det_one_sub_mul_comm (resolvent eigenvals z * Q) (F * Sᴴ)
  rw [← hFactor, Matrix.det_mul, hSmall]

theorem small_determinants_zero_at_eigenvalue {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hAway : ∀ i, z ≠ eigenvals i)
    (hRoot : (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Matrix.diagonal eigenvals + Q * F * Sᴴ)).det = 0) :
    (rightSmall eigenvals z Q F S).det = 0 ∧ (leftSmall eigenvals z Q F S).det = 0 := by
  rw [characteristic_factorisation eigenvals z Q F S hAway] at hRoot
  have hRight := (mul_eq_zero.mp hRoot).resolve_left (resolvent_denominator_det_ne_zero eigenvals z hAway)
  exact ⟨hRight, (small_determinants_equal eigenvals z Q F S).symm.trans hRight⟩

theorem original_right_eigenvector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (c : Matrix (Fin r) (Fin 1) ℂ)
    (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (hWX : W₀ * X₀ = 1)
    (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hAway : ∀ i, z ≠ eigenvals i) (hKernel : rightSmall eigenvals z Q F S * c = 0) :
    B * (X₀ * (resolvent eigenvals z * Q * c)) =
      z • (X₀ * (resolvent eigenvals z * Q * c)) := by
  have hBX : B * X₀ = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) := by
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [hWX, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hBX, Matrix.mul_assoc,
    right_resolvent_eigenvector eigenvals z Q F S c hAway hKernel, Matrix.mul_smul]

theorem original_left_eigenvector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ)
    (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (hWX : W₀ * X₀ = 1)
    (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hAway : ∀ i, z ≠ eigenvals i) (hKernel : d * leftSmall eigenvals z Q F S = 0) :
    ((d * Sᴴ * resolvent eigenvals z) * W₀) * B =
      z • ((d * Sᴴ * resolvent eigenvals z) * W₀) := by
  rw [hB]
  have hProduct : ((d * Sᴴ * resolvent eigenvals z) * W₀) *
      (X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀) =
      ((d * Sᴴ * resolvent eigenvals z) * (Matrix.diagonal eigenvals + Q * F * Sᴴ)) * W₀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₀ X₀, hWX, Matrix.one_mul]
  rw [hProduct, left_resolvent_eigenvector eigenvals z Q F S d hAway hKernel, Matrix.smul_mul]

theorem original_right_vector_ne_zero {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (c : Matrix (Fin r) (Fin 1) ℂ)
    (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (hWX : W₀ * X₀ = 1)
    (hc : c ≠ 0) (hKernel : rightSmall eigenvals z Q F S * c = 0) :
    X₀ * (resolvent eigenvals z * Q * c) ≠ 0 := by
  intro h
  apply right_resolvent_vector_ne_zero eigenvals z Q F S c hc hKernel
  have h' := congrArg (fun A => W₀ * A) h
  simpa only [← Matrix.mul_assoc, hWX, Matrix.one_mul, Matrix.mul_zero] using h'

theorem original_left_vector_ne_zero {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ)
    (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (hWX : W₀ * X₀ = 1)
    (hd : d ≠ 0) (hKernel : d * leftSmall eigenvals z Q F S = 0) :
    (d * Sᴴ * resolvent eigenvals z) * W₀ ≠ 0 := by
  intro h
  apply left_resolvent_vector_ne_zero eigenvals z Q F S d hd hKernel
  have h' := congrArg (fun A => A * X₀) h
  simpa only [Matrix.mul_assoc, hWX, Matrix.mul_one, Matrix.zero_mul] using h'

/-- The actual rational derivative of the small interaction matrix. A
separate analytic theorem identifies this expression with its derivative. -/
def interactionDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ) :
    Matrix (Fin s) (Fin r) ℂ := -(Sᴴ * resolvent eigenvals z * resolvent eigenvals z * Q)

theorem exact_resolvent_pairing {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (c : Matrix (Fin r) (Fin 1) ℂ) (d : Matrix (Fin 1) (Fin s) ℂ)
    (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (hWX : W₀ * X₀ = 1) :
    ((d * Sᴴ * resolvent eigenvals z) * W₀) *
      (X₀ * (resolvent eigenvals z * Q * c)) =
        -(d * interactionDerivative eigenvals z Q S * c) := by
  simp only [interactionDerivative, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W₀ X₀, hWX, Matrix.one_mul]

end NLAResolventVectorAlgebra

end

/-! Actual Jacobi determinant derivative, nonzero-adjugate criterion and robust tied maximum entry. -/

noncomputable section

namespace NLAMatrixJacobi

open Matrix
open scoped BigOperators Classical

def determinantMultilinear (r : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin r => Fin r → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

theorem determinantMultilinear_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    determinantMultilinear r A = A.det := rfl

theorem determinant_linearDeriv_apply {r : ℕ} (A H : Matrix (Fin r) (Fin r) ℂ) :
    (determinantMultilinear r).linearDeriv A H =
      ∑ i, ∑ j, A.adjugate j i * H i j := by
  erw [ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (A.updateRow i (H i)).det = _
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose, Matrix.transpose_apply]

/-- Jacobi's derivative formula uses the actual entrywise derivatives of A. -/
theorem hasDerivAt_det {r : ℕ} (A : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) (z : ℂ)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (H i j) z) :
    HasDerivAt (fun w => (A w).det)
      (∑ i, ∑ j, (A z).adjugate j i * H i j) z := by
  have hPi : HasDerivAt (fun w i j => A w i j) (fun i j => H i j) z := by
    simpa using (hasFDerivAt_pi.mpr (fun i =>
      hasFDerivAt_pi.mpr (fun j => (hA i j).hasFDerivAt))).hasDerivAt
  have h := ((determinantMultilinear r).hasFDerivAt (A z)).comp_hasDerivAt z hPi
  change HasDerivAt (fun w => (A w).det) ((determinantMultilinear r).linearDeriv (A z) H) z at h
  erw [determinant_linearDeriv_apply] at h
  exact h

theorem adjugate_ne_zero_of_det_derivative_ne_zero {r : ℕ}
    (A : ℂ → Matrix (Fin r) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) ℂ) (z d : ℂ)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (H i j) z)
    (hDet : HasDerivAt (fun w => (A w).det) d z) (hd : d ≠ 0) :
    (A z).adjugate ≠ 0 := by
  intro hZero
  have h := hasDerivAt_det A H z hA
  simp only [hZero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact hd (hDet.unique h)

theorem exists_nonzero_adjugate_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.adjugate ≠ 0) : ∃ i j, A.adjugate i j ≠ 0 := by
  by_contra h
  apply hA
  ext i j
  by_contra hij
  exact h ⟨i, j, hij⟩

theorem exists_largest_nonzero_adjugate_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.adjugate ≠ 0) :
    ∃ i j, A.adjugate i j ≠ 0 ∧ ∀ a b, ‖A.adjugate a b‖ ≤ ‖A.adjugate i j‖ := by
  obtain ⟨i, j, hij⟩ := exists_nonzero_adjugate_entry A hA
  obtain ⟨p, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r × Fin r))
    (fun p => ‖A.adjugate p.1 p.2‖) ⟨(i, j), Finset.mem_univ _⟩
  refine ⟨p.1, p.2, ?_, fun a b => hMax (a, b) (Finset.mem_univ _)⟩
  intro hz
  have h := hMax (i, j) (Finset.mem_univ _)
  rw [hz, norm_zero] at h
  exact hij (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- Selecting a maximum at the query retains a true entry even when maxima
are tied. The hypotheses are actual entry-error and actual maximum tests. -/
theorem selected_entry_retains_lower_bound {r : ℕ}
    (T A : Matrix (Fin r) (Fin r) ℂ) (i j a b : Fin r) (L δ : ℝ)
    (hLower : L ≤ ‖T a b‖) (hError : ∀ k l, ‖A k l - T k l‖ ≤ δ)
    (hMax : ∀ k l, ‖A k l‖ ≤ ‖A i j‖) : L - 2 * δ ≤ ‖T i j‖ := by
  have hFirst : ‖T a b‖ ≤ ‖A a b‖ + δ := by
    have h : ‖T a b‖ ≤ ‖T a b - A a b‖ + ‖A a b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T a b - A a b) (A a b)
    have he := hError a b
    rw [norm_sub_rev] at he
    linarith
  have hLast : ‖A i j‖ ≤ δ + ‖T i j‖ := by
    calc
      ‖A i j‖ ≤ ‖A i j - T i j‖ + ‖T i j‖ := by
        simpa only [sub_add_cancel] using norm_add_le (A i j - T i j) (T i j)
      _ ≤ δ + ‖T i j‖ := by linarith [hError i j]
  have hMiddle := hMax a b
  linarith

end NLAMatrixJacobi

end

/-! Actual rational derivatives and nonzero small adjugates derived from simple full characteristic roots. -/

noncomputable section

namespace NLAResolventVectorDifferentiation

open Matrix Polynomial NLAResolventVectorAlgebra NLAMatrixJacobi Filter
open scoped BigOperators ComplexConjugate Topology

theorem interaction_apply {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ) (j : Fin s) (k : Fin r) :
    interaction eigenvals z Q S j k =
      ∑ i, star (S i j) * (z - eigenvals i)⁻¹ * Q i k := by
  unfold interaction NLAResolventVectorAlgebra.resolvent
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

theorem interactionDerivative_apply {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ) (j : Fin s) (k : Fin r) :
    interactionDerivative eigenvals z Q S j k =
      ∑ i, star (S i j) * (-1 / (z - eigenvals i) ^ 2) * Q i k := by
  unfold interactionDerivative NLAResolventVectorAlgebra.resolvent
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : z - eigenvals i = 0
  · simp [hz]
  · field_simp [hz] <;> ring

theorem hasDerivAt_interaction_entry {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) (j : Fin s) (k : Fin r) :
    HasDerivAt (fun w => interaction eigenvals w Q S j k)
      (interactionDerivative eigenvals z Q S j k) z := by
  have hTerms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun w => star (S i j) * (w - eigenvals i)⁻¹ * Q i k)
        (star (S i j) * (-1 / (z - eigenvals i) ^ 2) * Q i k) z := by
    intro i _
    exact (HasDerivAt.const_mul (star (S i j))
      (((hasDerivAt_id z).sub_const (eigenvals i)).inv (sub_ne_zero.mpr (hAway i)))).mul_const _
  simpa only [interaction_apply, interactionDerivative_apply] using HasDerivAt.fun_sum hTerms

def rightSmallDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -(F * interactionDerivative eigenvals z Q S)

def leftSmallDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  -(interactionDerivative eigenvals z Q S * F)

theorem hasDerivAt_rightSmall_entry {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hAway : ∀ i, z ≠ eigenvals i) (i j : Fin r) :
    HasDerivAt (fun w => rightSmall eigenvals w Q F S i j)
      (rightSmallDerivative eigenvals z Q F S i j) z := by
  have hTerms : ∀ k ∈ (Finset.univ : Finset (Fin s)),
      HasDerivAt (fun w => F i k * interaction eigenvals w Q S k j)
        (F i k * interactionDerivative eigenvals z Q S k j) z := by
    intro k _
    exact HasDerivAt.const_mul _ (hasDerivAt_interaction_entry eigenvals z Q S hAway k j)
  convert! (hasDerivAt_const z ((1 : Matrix (Fin r) (Fin r) ℂ) i j)).sub
      (HasDerivAt.fun_sum hTerms) using 1 <;>
    simp only [rightSmall, rightSmallDerivative, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.neg_apply, zero_sub]

theorem hasDerivAt_leftSmall_entry {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hAway : ∀ i, z ≠ eigenvals i) (i j : Fin s) :
    HasDerivAt (fun w => leftSmall eigenvals w Q F S i j)
      (leftSmallDerivative eigenvals z Q F S i j) z := by
  have hTerms : ∀ k ∈ (Finset.univ : Finset (Fin r)),
      HasDerivAt (fun w => interaction eigenvals w Q S i k * F k j)
        (interactionDerivative eigenvals z Q S i k * F k j) z := by
    intro k _
    exact (hasDerivAt_interaction_entry eigenvals z Q S hAway i k).mul_const _
  convert! (hasDerivAt_const z ((1 : Matrix (Fin s) (Fin s) ℂ) i j)).sub
      (HasDerivAt.fun_sum hTerms) using 1 <;>
    simp only [leftSmall, leftSmallDerivative, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.neg_apply, zero_sub]

theorem characteristic_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar, Matrix.diagonal, h]

/-- A simple polynomial determinant factor forces a genuine nonzero
adjugate. The actual rational specialization supplies its factor identity. -/
theorem adjugate_ne_zero_of_separable_factor {r : ℕ}
    (A : ℂ → Matrix (Fin r) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) ℂ)
    (p d : Polynomial ℂ) (z : ℂ) (hSimple : p.Separable) (hRoot : p.eval z = 0)
    (hSmall : (A z).det = 0) (hA : ∀ i j, HasDerivAt (fun w => A w i j) (H i j) z)
    (hFactor : (fun w => d.eval w * (A w).det) =ᶠ[𝓝 z] (fun w => p.eval w)) :
    (A z).adjugate ≠ 0 := by
  intro hZero
  have hDet := NLAMatrixJacobi.hasDerivAt_det A H z hA
  simp only [hZero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hDet
  have hProduct := (d.hasDerivAt z).mul hDet
  simp only [hSmall, mul_zero, add_zero] at hProduct
  have hZeroDerivative := hProduct.congr_of_eventuallyEq hFactor.symm
  have hDerivative := (p.hasDerivAt z).unique hZeroDerivative
  have hNonzero := hSimple.eval₂_derivative_ne_zero (RingHom.id ℂ) hRoot
  exact hNonzero hDerivative

theorem eventually_away_from_reference {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) : ∀ᶠ w in 𝓝 z, ∀ i, w ≠ eigenvals i := by
  have hNot : z ∉ Set.range eigenvals := by
    rintro ⟨i, hi⟩
    exact hAway i hi.symm
  have hOpen := (Set.finite_range eigenvals).isClosed.isOpen_compl
  filter_upwards [hOpen.mem_nhds hNot] with w hw i he
  exact hw ⟨i, he.symm⟩

/-- A genuine simple eigenvalue of the full reference-coordinate matrix
forces a nonzero right small adjugate. No cofactor or Jacobi witness is input. -/
theorem right_adjugate_ne_zero_at_simple_root {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i)
    (hSimple : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.Separable)
    (hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval z = 0) :
    (rightSmall eigenvals z Q F S).adjugate ≠ 0 := by
  have hSmall := (small_determinants_zero_at_eigenvalue eigenvals z Q F S hAway
    (by simpa only [characteristic_eval] using hRoot)).1
  apply adjugate_ne_zero_of_separable_factor (fun w => rightSmall eigenvals w Q F S)
    (rightSmallDerivative eigenvals z Q F S)
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly (Matrix.diagonal eigenvals).charpoly
    z hSimple hRoot hSmall (hasDerivAt_rightSmall_entry eigenvals z Q F S hAway)
  filter_upwards [eventually_away_from_reference eigenvals z hAway] with w hw
  rw [characteristic_eval, characteristic_eval]
  exact (characteristic_factorisation eigenvals w Q F S hw).symm

theorem left_adjugate_ne_zero_at_simple_root {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i)
    (hSimple : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.Separable)
    (hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval z = 0) :
    (leftSmall eigenvals z Q F S).adjugate ≠ 0 := by
  have hSmall := (small_determinants_zero_at_eigenvalue eigenvals z Q F S hAway
    (by simpa only [characteristic_eval] using hRoot)).2
  apply adjugate_ne_zero_of_separable_factor (fun w => leftSmall eigenvals w Q F S)
    (leftSmallDerivative eigenvals z Q F S)
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly (Matrix.diagonal eigenvals).charpoly
    z hSimple hRoot hSmall (hasDerivAt_leftSmall_entry eigenvals z Q F S hAway)
  filter_upwards [eventually_away_from_reference eigenvals z hAway] with w hw
  rw [characteristic_eval, characteristic_eval, ← small_determinants_equal eigenvals w Q F S]
  exact (characteristic_factorisation eigenvals w Q F S hw).symm

end NLAResolventVectorDifferentiation

end

/-! Actual finite determinant and adjugate entry bounds from explicit entry magnitudes. -/

noncomputable section

namespace NLACofactorEntryBounds

open Matrix
open scoped BigOperators

theorem norm_sign_smul (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := by
  obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · rw [h]
    simp
  · rw [h]
    simp

theorem determinant_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hEntry : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * M ^ n := by
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤
        ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), M ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_sign_smul, norm_prod]
      have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (A (σ i) i))
        (fun i _ => hEntry (σ i) i)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    _ = (n.factorial : ℝ) * M ^ n := by simp [Fintype.card_perm]

theorem adjugate_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hEntry : ∀ i j, ‖A i j‖ ≤ M) (i j : Fin n) :
    ‖A.adjugate i j‖ ≤ ((n - 1).factorial : ℝ) * M ^ (n - 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    simpa only [Nat.add_sub_cancel] using determinant_entry_bound
      (A.submatrix j.succAbove i.succAbove) M hM (fun a b => hEntry _ _)

end NLACofactorEntryBounds

end

/-! Actual Euclidean resolvent and small-matrix norm caps on a pole-avoiding root disk. -/

noncomputable section

namespace NLAResolventNormCaps

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open scoped Matrix.Norms.L2Operator

theorem local_pole_distance {n : ℕ} (eigenvals : Fin n → ℂ) (μ z : ℂ)
    (H : ℝ) (hH : 0 < H) (hPoles : ∀ i, H⁻¹ ≤ ‖μ - eigenvals i‖)
    (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) (i : Fin n) :
    (2 * H)⁻¹ ≤ ‖z - eigenvals i‖ := by
  have hTriangle : ‖μ - eigenvals i‖ ≤ ‖μ - z‖ + ‖z - eigenvals i‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (μ - z) (z - eigenvals i)
  have hRadius : ‖μ - z‖ ≤ (2 * H)⁻¹ := by simpa only [norm_sub_rev] using hz
  have hIdentity : H⁻¹ = 2 * (2 * H)⁻¹ := by field_simp [ne_of_gt hH]
  linarith [hPoles i]

theorem resolvent_norm_on_root_disk {n : ℕ} (eigenvals : Fin n → ℂ) (μ z : ℂ)
    (H : ℝ) (hH : 0 < H) (hPoles : ∀ i, H⁻¹ ≤ ‖μ - eigenvals i‖)
    (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) :
    ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H ∧ (∀ i, z ≠ eigenvals i) := by
  have hDistance := local_pole_distance eigenvals μ z H hH hPoles hz
  have hAway : ∀ i, z ≠ eigenvals i := by
    intro i he
    have h := hDistance i
    rw [he, sub_self, norm_zero] at h
    exact (inv_pos.mpr (by positivity : 0 < 2 * H)).not_ge h
  refine ⟨?_, hAway⟩
  unfold NLAResolventVectorAlgebra.resolvent
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * H)).mpr
  intro i
  rw [norm_inv]
  have hNormPos := lt_of_lt_of_le (inv_pos.mpr (by positivity : 0 < 2 * H)) (hDistance i)
  simpa only [inv_inv] using (inv_le_inv₀ hNormPos
    (inv_pos.mpr (by positivity : 0 < 2 * H))).mpr (hDistance i)

theorem interaction_norm_cap {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖interaction eigenvals z Q S‖ ≤ 2 * H := by
  unfold interaction
  calc
    ‖Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals z * Q‖ ≤
        (‖Sᴴ‖ * ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖) * ‖Q‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg Q))
    _ ≤ (1 * (2 * H)) * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = 2 * H := by ring

theorem interactionDerivative_norm_cap {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖interactionDerivative eigenvals z Q S‖ ≤ 4 * H ^ 2 := by
  unfold interactionDerivative
  rw [norm_neg]
  have hFirst := Matrix.l2_opNorm_mul Sᴴ (NLAResolventVectorAlgebra.resolvent eigenvals z)
  have hSecond := Matrix.l2_opNorm_mul (Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals z)
    (NLAResolventVectorAlgebra.resolvent eigenvals z)
  have hThird := Matrix.l2_opNorm_mul
    (Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals z * NLAResolventVectorAlgebra.resolvent eigenvals z) Q
  have hBound := hThird.trans (mul_le_mul_of_nonneg_right
    (hSecond.trans (mul_le_mul_of_nonneg_right hFirst (norm_nonneg _))) (norm_nonneg Q))
  rw [Matrix.l2_opNorm_conjTranspose] at hBound
  calc
    _ ≤ ((‖S‖ * ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖) *
      ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖) * ‖Q‖ := hBound
    _ ≤ ((1 * (2 * H)) * (2 * H)) * 1 := by gcongr
    _ = 4 * H ^ 2 := by ring

theorem matrix_one_norm_le (r : ℕ) : ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)

theorem small_matrix_norm_caps {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (H : ℝ) (hH : 100 ≤ H)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖rightSmall eigenvals z Q F S‖ ≤ H ^ 3 ∧
      ‖leftSmall eigenvals z Q F S‖ ≤ H ^ 3 ∧
      ‖rightSmallDerivative eigenvals z Q F S‖ ≤ H ^ 4 ∧
      ‖leftSmallDerivative eigenvals z Q F S‖ ≤ H ^ 4 := by
  have hH0 : 0 ≤ H := by linarith
  have hJ := interaction_norm_cap eigenvals z Q S H hH0 hQ hS hR
  have hJ' := interactionDerivative_norm_cap eigenvals z Q S H hH0 hQ hS hR
  have hCube : 1 + H * (2 * H) ≤ H ^ 3 := by
    have h := mul_nonneg (sq_nonneg H) (show 0 ≤ H - 3 by linarith)
    nlinarith [sq_nonneg (H - 1)]
  have hQuartic : H * (4 * H ^ 2) ≤ H ^ 4 := by
    have h := mul_nonneg (pow_nonneg hH0 3) (show 0 ≤ H - 4 by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rightSmall
    exact ((norm_sub_le _ _).trans (add_le_add (matrix_one_norm_le r)
      ((Matrix.l2_opNorm_mul F _).trans (mul_le_mul hF hJ (norm_nonneg _) hH0)))).trans hCube
  · unfold leftSmall
    have hMul := (Matrix.l2_opNorm_mul (interaction eigenvals z Q S) F).trans
      (mul_le_mul hJ hF (norm_nonneg F) (by positivity : 0 ≤ 2 * H))
    have h := (norm_sub_le _ _).trans (add_le_add (matrix_one_norm_le s) hMul)
    exact h.trans (by nlinarith [hCube])
  · unfold rightSmallDerivative
    rw [norm_neg]
    exact ((Matrix.l2_opNorm_mul F _).trans
      (mul_le_mul hF hJ' (norm_nonneg _) hH0)).trans hQuartic
  · unfold leftSmallDerivative
    rw [norm_neg]
    exact ((Matrix.l2_opNorm_mul _ F).trans
      (mul_le_mul hJ' hF (norm_nonneg F) (by positivity : 0 ≤ 4 * H ^ 2))).trans
        (by nlinarith [hQuartic])

end NLAResolventNormCaps

end

/-! Actual factorial and Frobenius-derived Euclidean adjugate operator caps. -/

noncomputable section

namespace NLAResolventCofactorCaps

open Matrix WithLp DeterministicSpectralRegularisation
open NLACofactorEntryBounds NLAResolventVectorAlgebra NLAResolventNormCaps
open scoped BigOperators Matrix.Norms.L2Operator

theorem entry_le_operatorNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin r) := toLp 2 (Pi.single j (1 : ℂ))
  calc
    ‖A i j‖ = ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r)) i‖ := by
      simp [Matrix.mulVec_single_one, Matrix.col_apply]
    _ ≤ ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r))‖ :=
      PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v
    _ = ‖A‖ := by simp [v]

theorem operatorNorm_le_card_mul_entry_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hEntry : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ (r : ℝ) * M := by
  have hFrob : frobeniusSquared A ≤ (r : ℝ) ^ 2 * M ^ 2 := by
    unfold frobeniusSquared
    calc
      (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ ∑ _i : Fin r, ∑ _j : Fin r, M ^ 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hEntry i j) 2))
      _ = (r : ℝ) ^ 2 * M ^ 2 := by simp; ring
  apply (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Nat.cast_nonneg r) hM)).mp
  exact (operatorNorm_square_le_frobeniusSquared A).trans (by simpa only [mul_pow] using hFrob)

theorem factorial_cast_le_real_pow (r : ℕ) (H : ℝ) (hRH : (r : ℝ) ≤ H) :
    (r.factorial : ℝ) ≤ H ^ r := by
  have hNat : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  exact hNat.trans (pow_le_pow_left₀ (Nat.cast_nonneg r) hRH r)

theorem adjugate_operator_cap {r N : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (H : ℝ) (hH : 1 ≤ H) (hDimension : r ≤ N) (hNH : (N : ℝ) ≤ H)
    (hA : ‖A‖ ≤ H ^ 3) : ‖A.adjugate‖ ≤ H ^ (4 * N) := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hEntry : ∀ i j, ‖A i j‖ ≤ H ^ 3 := fun i j => (entry_le_operatorNorm A i j).trans hA
  cases r with
  | zero =>
    have hZero : A.adjugate = 0 := by ext i; exact Fin.elim0 i
    simp only [hZero, norm_zero]
    exact pow_nonneg hH0 _
  | succ k =>
    have hRH : ((k + 1 : ℕ) : ℝ) ≤ H := by
      exact (by exact_mod_cast hDimension : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hNH
    have hFact := factorial_cast_le_real_pow (k + 1) H hRH
    have hAdj : ‖A.adjugate‖ ≤ ((k + 1 : ℕ) : ℝ) *
        ((k.factorial : ℝ) * (H ^ 3) ^ k) := by
      exact operatorNorm_le_card_mul_entry_bound A.adjugate _ (by positivity)
        (fun i j => by simpa only [Nat.succ_sub_one] using
          adjugate_entry_bound A (H ^ 3) (pow_nonneg hH0 _) hEntry i j)
    calc
      ‖A.adjugate‖ ≤ ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * (H ^ 3) ^ k) := hAdj
      _ = ((k + 1).factorial : ℝ) * (H ^ 3) ^ k := by rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ H ^ (k + 1) * (H ^ 3) ^ k :=
        mul_le_mul_of_nonneg_right hFact (pow_nonneg (pow_nonneg hH0 _) _)
      _ = H ^ (k + 1 + 3 * k) := by rw [← pow_mul, ← pow_add]
      _ ≤ H ^ (4 * N) := pow_le_pow_right₀ hH (by omega)

theorem small_adjugate_norm_caps {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ≤ H)
    (hr : r ≤ n) (hs : s ≤ n) (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖(rightSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n) ∧
      ‖(leftSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n) := by
  have hCaps := small_matrix_norm_caps eigenvals z Q F S H hH hQ hS hF hR
  have hH1 : 1 ≤ H := by linarith
  exact ⟨adjugate_operator_cap _ H hH1 hr hnH hCaps.1,
    adjugate_operator_cap _ H hH1 hs hnH hCaps.2.1⟩

end NLAResolventCofactorCaps

end

/-! Actual differentiated cofactor formula and finite derivative entry bound. -/

noncomputable section

namespace NLAAdjugateDifferentiation

open Matrix NLAMatrixJacobi NLACofactorEntryBounds
open scoped BigOperators

def adjugateDerivative : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ →
    Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ
  | 0, _, _ => 0
  | r + 1, A, H => fun i j => (-1 : ℂ) ^ (j.val + i.val) *
      ∑ a, ∑ b, (A.submatrix j.succAbove i.succAbove).adjugate b a *
        H (j.succAbove a) (i.succAbove b)

theorem hasDerivAt_adjugate_entry {r : ℕ} (A : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) (z : ℂ)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (H i j) z) (i j : Fin r) :
    HasDerivAt (fun w => (A w).adjugate i j) (adjugateDerivative (A z) H i j) z := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    have h := NLAMatrixJacobi.hasDerivAt_det
      (fun w => (A w).submatrix j.succAbove i.succAbove)
      (H.submatrix j.succAbove i.succAbove) z
      (fun a b => hA (j.succAbove a) (i.succAbove b))
    convert! HasDerivAt.const_mul ((-1 : ℂ) ^ (j.val + i.val)) h using 1 <;>
      simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, adjugateDerivative,
        Matrix.submatrix_apply]

theorem adjugateDerivative_entry_bound {r : ℕ}
    (A H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (M D : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : ∀ i j, ‖A i j‖ ≤ M)
    (hH : ∀ i j, ‖H i j‖ ≤ D) (i j : Fin (r + 1)) :
    ‖adjugateDerivative A H i j‖ ≤
      (r : ℝ) ^ 2 * ((r - 1).factorial : ℝ) * M ^ (r - 1) * D := by
  simp only [adjugateDerivative, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  let C := ((r - 1).factorial : ℝ) * M ^ (r - 1)
  have hC : 0 ≤ C := by positivity
  calc
    ‖∑ a, ∑ b, (A.submatrix j.succAbove i.succAbove).adjugate b a *
        H (j.succAbove a) (i.succAbove b)‖ ≤
      ∑ a : Fin r, ∑ b : Fin r, ‖(A.submatrix j.succAbove i.succAbove).adjugate b a *
        H (j.succAbove a) (i.succAbove b)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
    _ ≤ ∑ _a : Fin r, ∑ _b : Fin r, C * D := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul]
      exact mul_le_mul
        (adjugate_entry_bound (A.submatrix j.succAbove i.succAbove) M hM (fun a b => hA _ _) b a)
        (hH _ _) (norm_nonneg _) hC
    _ = (r : ℝ) ^ 2 * ((r - 1).factorial : ℝ) * M ^ (r - 1) * D := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
      ring

end NLAAdjugateDifferentiation

end

/-! Actual six-n exponent Euclidean cofactor derivative caps derived from small-matrix bounds. -/

noncomputable section

namespace NLAResolventAdjugateDerivativeCaps

open Matrix NLAAdjugateDifferentiation NLAResolventCofactorCaps
open NLAResolventVectorAlgebra NLAResolventVectorDifferentiation NLAResolventNormCaps
open scoped Matrix.Norms.L2Operator

theorem adjugate_derivative_operator_cap {r N : ℕ}
    (A A' : Matrix (Fin r) (Fin r) ℂ) (H : ℝ) (hH : 1 ≤ H)
    (hDimension : r ≤ N) (hNH : (N : ℝ) ≤ H)
    (hA : ‖A‖ ≤ H ^ 3) (hA' : ‖A'‖ ≤ H ^ 4) :
    ‖adjugateDerivative A A'‖ ≤ H ^ (6 * N) := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  cases r with
  | zero =>
    have hz : adjugateDerivative A A' = 0 := by ext i; exact Fin.elim0 i
    rw [hz, norm_zero]
    exact pow_nonneg hH0 _
  | succ r =>
    cases r with
    | zero =>
      have hz : adjugateDerivative A A' = 0 := by ext i j; simp [adjugateDerivative]
      rw [hz, norm_zero]
      exact pow_nonneg hH0 _
    | succ k =>
      have hRH : ((k + 2 : ℕ) : ℝ) ≤ H :=
        (by exact_mod_cast hDimension : ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ)).trans hNH
      have hRH' : (k : ℝ) + 2 ≤ H := by simpa only [Nat.cast_add, Nat.cast_ofNat] using hRH
      have hkH : (k : ℝ) ≤ H := by linarith
      have hk1H : ((k + 1 : ℕ) : ℝ) ≤ H := by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
      have hFact := factorial_cast_le_real_pow k H hkH
      have hCard : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ H ^ 3 := by
        calc
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ H * H ^ 2 := by gcongr
          _ = H ^ 3 := by ring
      have hEntry : ∀ i j, ‖A i j‖ ≤ H ^ 3 := fun i j => (entry_le_operatorNorm A i j).trans hA
      have hEntry' : ∀ i j, ‖A' i j‖ ≤ H ^ 4 := fun i j => (entry_le_operatorNorm A' i j).trans hA'
      have hAdjEntry (i j : Fin (k + 1 + 1)) :
          ‖adjugateDerivative A A' i j‖ ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) * (H ^ 3) ^ k * H ^ 4 := by
        simpa only [Nat.succ_sub_one] using
          NLAAdjugateDifferentiation.adjugateDerivative_entry_bound
            (r := k + 1) (A := A) (H := A') (M := H ^ 3) (D := H ^ 4)
            (hM := pow_nonneg hH0 _) (hD := pow_nonneg hH0 _) (hA := hEntry) (hH := hEntry') i j
      have hBound := operatorNorm_le_card_mul_entry_bound (adjugateDerivative A A')
        (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) * (H ^ 3) ^ k * H ^ 4)
        (by positivity) hAdjEntry
      calc
        ‖adjugateDerivative A A'‖ ≤ ((k + 2 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) * (H ^ 3) ^ k * H ^ 4) := hBound
        _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) *
          (k.factorial : ℝ) * (H ^ 3) ^ k * H ^ 4 := by ring
        _ ≤ H ^ 3 * H ^ k * (H ^ 3) ^ k * H ^ 4 := by gcongr
        _ = H ^ (4 * k + 7) := by simp only [← pow_mul, ← pow_add]; congr 1 <;> omega
        _ ≤ H ^ (6 * N) := pow_le_pow_right₀ hH (by omega)

theorem actual_small_adjugate_derivative_caps {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖adjugateDerivative (rightSmall eigenvals z Q F S) (rightSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n) ∧
      ‖adjugateDerivative (leftSmall eigenvals z Q F S) (leftSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n) := by
  have hCaps := small_matrix_norm_caps eigenvals z Q F S H hH hQ hS hF hR
  have hH1 : 1 ≤ H := by linarith
  exact ⟨adjugate_derivative_operator_cap _ _ H hH1 hr hnH hCaps.1 hCaps.2.2.1,
    adjugate_derivative_operator_cap _ _ H hH1 hs hnH hCaps.2.1 hCaps.2.2.2⟩

end NLAResolventAdjugateDerivativeCaps

end

/-! Actual exponential Taylor relative approximation and true weighted-objective transfer. -/

noncomputable section

namespace NLAExponentialWeightApproximation

open scoped BigOperators

/-- The elementary exponential-series term bound gives the needed factorial
estimate directly; no Stirling asymptotic or approximation witness is assumed. -/
theorem factorial_ratio_bound (r : ℝ) (hr : 0 ≤ r) (l : ℕ) (hl : 0 < l) :
    r ^ l / (l.factorial : ℝ) ≤ (r / (l : ℝ)) ^ l * Real.exp (l : ℝ) := by
  have hL : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have ht := Real.pow_div_factorial_le_exp (l : ℝ) (show 0 ≤ (l : ℝ) by positivity) l
  calc
    r ^ l / (l.factorial : ℝ) =
        (r / (l : ℝ)) ^ l * ((l : ℝ) ^ l / (l.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ r hL]
    _ ≤ (r / (l : ℝ)) ^ l * Real.exp (l : ℝ) :=
      mul_le_mul_of_nonneg_left ht (by positivity)

/-- A concrete relative Taylor remainder estimate. The generous degree budget
makes the proof uniform over every complex phase, including zero. -/
theorem exp_taylor_relative (x : ℂ) (l : ℕ) (hl : 8 ≤ l)
    (hx : ‖x‖ ≤ (l : ℝ) / 32) :
    ‖Complex.exp x - ∑ m ∈ Finset.range l, x ^ m / (m.factorial : ℂ)‖ ≤
      (1 / 100 : ℝ) * ‖Complex.exp x‖ := by
  have hlPos : 0 < l := by omega
  have hL : 0 < (l : ℝ) := by exact_mod_cast hlPos
  have hSucc : 0 < ((l + 1 : ℕ) : ℝ) := by positivity
  have hSmallRatio : ‖x‖ / ((l + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hSucc).mpr
    push_cast
    linarith
  have hRem := Complex.exp_bound' (x := x) (n := l) hSmallRatio
  have hFactorial := factorial_ratio_bound ‖x‖ (norm_nonneg _) l hlPos
  have hRemFact : ‖Complex.exp x - ∑ m ∈ Finset.range l, x ^ m / (m.factorial : ℂ)‖ ≤
      ((‖x‖ / (l : ℝ)) ^ l * Real.exp (l : ℝ)) * 2 :=
    hRem.trans (mul_le_mul_of_nonneg_right hFactorial (by norm_num))
  have hInverse : ‖Complex.exp (-x)‖ ≤ Real.exp (l : ℝ) := by
    apply (Complex.norm_exp_le_exp_norm (-x)).trans
    apply Real.exp_le_exp.mpr
    simpa only [norm_neg] using (show ‖x‖ ≤ (l : ℝ) by linarith)
  have hRatio : ‖x‖ / (l : ℝ) ≤ 1 / 32 := by
    exact (div_le_iff₀ hL).mpr (by linarith)
  have hBaseNonneg : 0 ≤ (‖x‖ / (l : ℝ)) * Real.exp 1 * Real.exp 1 := by positivity
  have hBase : (‖x‖ / (l : ℝ)) * Real.exp 1 * Real.exp 1 ≤ 1 / 2 := by
    calc
      _ ≤ (1 / 32 : ℝ) * 3 * 3 :=
        mul_le_mul (mul_le_mul hRatio Real.exp_one_lt_three.le (Real.exp_nonneg _) (by norm_num))
          Real.exp_one_lt_three.le (Real.exp_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hProduct : ‖Complex.exp x - ∑ m ∈ Finset.range l, x ^ m / (m.factorial : ℂ)‖ *
      ‖Complex.exp (-x)‖ ≤ (1 / 100 : ℝ) := by
    calc
      _ ≤ (((‖x‖ / (l : ℝ)) ^ l * Real.exp (l : ℝ)) * 2) * Real.exp (l : ℝ) :=
        mul_le_mul hRemFact hInverse (norm_nonneg _) (by positivity)
      _ = 2 * ((‖x‖ / (l : ℝ)) * Real.exp 1 * Real.exp 1) ^ l := by
        simp only [mul_pow, ← Real.exp_nat_mul, mul_one]
        ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ l := by
        gcongr
      _ ≤ 2 * (1 / 2 : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hIdentity : ‖Complex.exp (-x)‖ * ‖Complex.exp x‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add]
    simp
  calc
    _ = (‖Complex.exp x - ∑ m ∈ Finset.range l, x ^ m / (m.factorial : ℂ)‖ *
          ‖Complex.exp (-x)‖) * ‖Complex.exp x‖ := by rw [mul_assoc, hIdentity, mul_one]
    _ ≤ (1 / 100 : ℝ) * ‖Complex.exp x‖ :=
      mul_le_mul_of_nonneg_right hProduct (norm_nonneg _)

/-- The actual finite Taylor polynomial, with explicit field coefficients. -/
def weightPolynomial (c0 : ℂ) (M : ℕ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.monomial m ((-c0) ^ m / (m.factorial : ℂ))

theorem weightPolynomial_eval (c0 z : ℂ) (M : ℕ) :
    (weightPolynomial c0 M).eval z =
      ∑ m ∈ Finset.range (M + 1), ((-c0) * z) ^ m / (m.factorial : ℂ) := by
  simp only [weightPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_pow]
  ring

theorem weightPolynomial_natDegree (c0 : ℂ) (M : ℕ) :
    (weightPolynomial c0 M).natDegree ≤ M := by
  unfold weightPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_monomial_le _).trans (by simpa using Finset.mem_range.mp hm)

theorem weightPolynomial_coeff (c0 : ℂ) (M m : ℕ) (hm : m ≤ M) :
    (weightPolynomial c0 M).coeff m = (-c0) ^ m / (m.factorial : ℂ) := by
  simp [weightPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    show m < M + 1 by omega]

theorem weightPolynomial_coeff_zero (c0 : ℂ) (M : ℕ) :
    (weightPolynomial c0 M).coeff 0 = 1 := by
  rw [weightPolynomial_coeff c0 M 0 (by omega)]
  simp

/-- Source coefficient recurrence, with the integer denominator nonzero. -/
theorem weightPolynomial_coeff_succ (c0 : ℂ) (M m : ℕ) (hm : m < M) :
    (weightPolynomial c0 M).coeff (m + 1) =
      (weightPolynomial c0 M).coeff m * (-c0) / ((m + 1 : ℕ) : ℂ) := by
  rw [weightPolynomial_coeff c0 M (m + 1) (by omega),
    weightPolynomial_coeff c0 M m (by omega), pow_succ, Nat.factorial_succ,
    Nat.cast_mul]
  ring

/-- Constructed degree64A polynomial approximates exp(-c0*z) relatively on the
whole radius-two disk, rather than assuming an approximation certificate. -/
theorem weightPolynomial_relative_error (A : ℕ) (hA : 1 ≤ A) (c0 z : ℂ)
    (hc0 : ‖c0‖ ≤ (A : ℝ)) (hz : ‖z‖ ≤ 2) :
    ‖(weightPolynomial c0 (64 * A)).eval z - Complex.exp ((-c0) * z)‖ ≤
      (1 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ := by
  rw [weightPolynomial_eval, norm_sub_rev]
  apply exp_taylor_relative _ (64 * A + 1) (by omega)
  calc
    ‖(-c0) * z‖ = ‖c0‖ * ‖z‖ := by simp only [norm_mul, norm_neg]
    _ ≤ (A : ℝ) * 2 := mul_le_mul hc0 hz (norm_nonneg _) (by positivity)
    _ ≤ ((64 * A + 1 : ℕ) : ℝ) / 32 := by push_cast; linarith

/-- The manuscript's computable absolute-coordinate budget implies the norm
budget and the required positive integer degree, with no norm oracle. -/
theorem weightPolynomial_relative_error_of_coordinate_budget (A : ℕ) (c0 z : ℂ)
    (hA : 1 + |c0.re| + |c0.im| ≤ (A : ℝ)) (hz : ‖z‖ ≤ 2) :
    ‖(weightPolynomial c0 (64 * A)).eval z - Complex.exp ((-c0) * z)‖ ≤
      (1 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ := by
  have hPos : 1 ≤ A := by
    have : (1 : ℝ) ≤ (A : ℝ) := by linarith [abs_nonneg c0.re, abs_nonneg c0.im]
    exact_mod_cast this
  apply weightPolynomial_relative_error A hPos c0 z _ hz
  exact (Complex.norm_le_abs_re_add_abs_im c0).trans (by linarith)

/-- Quantitative exponential norm change from an actual additive error. -/
theorem exp_norm_upper_of_sub_norm_le (a b : ℂ) (δ : ℝ) (hab : ‖a - b‖ ≤ δ) :
    ‖Complex.exp a‖ ≤ Real.exp δ * ‖Complex.exp b‖ := by
  calc
    ‖Complex.exp a‖ = ‖Complex.exp (a - b)‖ * ‖Complex.exp b‖ := by
      rw [← norm_mul, ← Complex.exp_add, sub_add_cancel]
    _ ≤ Real.exp δ * ‖Complex.exp b‖ :=
      mul_le_mul_of_nonneg_right
        ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hab)) (norm_nonneg _)

theorem exp_norm_bounds_of_sub_norm_le (a b : ℂ) (δ : ℝ) (hab : ‖a - b‖ ≤ δ) :
    Real.exp (-δ) * ‖Complex.exp b‖ ≤ ‖Complex.exp a‖ ∧
    ‖Complex.exp a‖ ≤ Real.exp δ * ‖Complex.exp b‖ := by
  refine ⟨?_, exp_norm_upper_of_sub_norm_le a b δ hab⟩
  have hBack := exp_norm_upper_of_sub_norm_le b a δ ((norm_sub_rev b a).trans_le hab)
  calc
    _ ≤ Real.exp (-δ) * (Real.exp δ * ‖Complex.exp a‖) :=
      mul_le_mul_of_nonneg_left hBack (Real.exp_nonneg _)
    _ = ‖Complex.exp a‖ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem weightPolynomial_norm_bounds (A : ℕ) (hA : 1 ≤ A) (c0 z : ℂ)
    (hc0 : ‖c0‖ ≤ (A : ℝ)) (hz : ‖z‖ ≤ 2) :
    (99 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ ≤ ‖(weightPolynomial c0 (64 * A)).eval z‖ ∧
    ‖(weightPolynomial c0 (64 * A)).eval z‖ ≤ (101 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ := by
  have hError := weightPolynomial_relative_error A hA c0 z hc0 hz
  have hLower := norm_le_norm_sub_add (Complex.exp ((-c0) * z))
    ((weightPolynomial c0 (64 * A)).eval z)
  have hUpper := norm_le_norm_sub_add ((weightPolynomial c0 (64 * A)).eval z)
    (Complex.exp ((-c0) * z))
  rw [norm_sub_rev] at hLower
  constructor <;> linarith

/-- The source factors 0.99 exp(-0.02) and 1.01 exp(0.02) comparison factors are derived
from the constructed Taylor polynomial and the supplied 1/100 field error. -/
theorem weightPolynomial_true_exp_bounds (A : ℕ) (hA : 1 ≤ A) (c c0 z : ℂ)
    (hc0 : ‖c0‖ ≤ (A : ℝ)) (hClose : ‖c0 - c‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 2) :
    (99 / 100 : ℝ) * Real.exp (-1 / 50) * ‖Complex.exp ((-c) * z)‖ ≤
      ‖(weightPolynomial c0 (64 * A)).eval z‖ ∧
    ‖(weightPolynomial c0 (64 * A)).eval z‖ ≤
      (101 / 100 : ℝ) * Real.exp (1 / 50) * ‖Complex.exp ((-c) * z)‖ := by
  have hDiff : ‖(-c0) * z - (-c) * z‖ ≤ (1 / 50 : ℝ) := by
    have hEq : (-c0) * z - (-c) * z = (c - c0) * z := by ring
    rw [hEq, norm_mul]
    have hC : ‖c - c0‖ ≤ (1 / 100 : ℝ) := (norm_sub_rev c c0).trans_le hClose
    calc
      _ ≤ (1 / 100 : ℝ) * 2 := mul_le_mul hC hz (norm_nonneg _) (by norm_num)
      _ = 1 / 50 := by norm_num
  have hExp := exp_norm_bounds_of_sub_norm_le ((-c0) * z) ((-c) * z) (1 / 50) hDiff
  have hT := weightPolynomial_norm_bounds A hA c0 z hc0 hz
  constructor
  · calc
      _ = (99 / 100 : ℝ) * (Real.exp (-(1 / 50)) * ‖Complex.exp ((-c) * z)‖) := by ring
      _ ≤ (99 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ :=
        mul_le_mul_of_nonneg_left hExp.1 (by norm_num)
      _ ≤ _ := hT.1
  · calc
      _ ≤ (101 / 100 : ℝ) * ‖Complex.exp ((-c0) * z)‖ := hT.2
      _ ≤ (101 / 100 : ℝ) * (Real.exp (1 / 50) * ‖Complex.exp ((-c) * z)‖) :=
        mul_le_mul_of_nonneg_left hExp.2 (by norm_num)
      _ = _ := by ring

/-- Exact product-degree budget for the polynomial that the ordinary sampler
must evaluate. No polynomial multiplication running time is asserted. -/
theorem weighted_product_natDegree (g : Polynomial ℂ) (D A : ℕ) (c0 : ℂ)
    (hD : g.natDegree ≤ D) :
    (g * weightPolynomial c0 (64 * A)).natDegree ≤ D + 64 * A := by
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hD (weightPolynomial_natDegree c0 (64 * A)))

theorem weighted_product_bounds (g : Polynomial ℂ) (A : ℕ) (hA : 1 ≤ A) (c c0 z : ℂ)
    (hc0 : ‖c0‖ ≤ (A : ℝ)) (hClose : ‖c0 - c‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 2) :
    ((99 / 100 : ℝ) * Real.exp (-1 / 50)) * ‖g.eval z * Complex.exp ((-c) * z)‖ ≤
      ‖(g * weightPolynomial c0 (64 * A)).eval z‖ ∧
    ‖(g * weightPolynomial c0 (64 * A)).eval z‖ ≤
      ((101 / 100 : ℝ) * Real.exp (1 / 50)) * ‖g.eval z * Complex.exp ((-c) * z)‖ := by
  have hT := weightPolynomial_true_exp_bounds A hA c c0 z hc0 hClose hz
  rw [Polynomial.eval_mul, norm_mul, norm_mul]
  constructor
  · calc
      _ = ‖g.eval z‖ * ((99 / 100 : ℝ) * Real.exp (-1 / 50) * ‖Complex.exp ((-c) * z)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT.1 (norm_nonneg _)
  · calc
      _ ≤ ‖g.eval z‖ * ((101 / 100 : ℝ) * Real.exp (1 / 50) * ‖Complex.exp ((-c) * z)‖) :=
        mul_le_mul_of_nonneg_left hT.2 (norm_nonneg _)
      _ = _ := by ring

/-- The required 0.9 weighted margin follows from exp(x)≥1+x and rational
arithmetic; no numerical transcendental oracle is used. -/
theorem weighted_retention_margin :
    (9 / 10 : ℝ) * ((101 / 100 : ℝ) * Real.exp (1 / 50)) ≤
      (977 / 1000 : ℝ) * ((99 / 100 : ℝ) * Real.exp (-1 / 50)) := by
  have hExp : (24 / 25 : ℝ) ≤ Real.exp (-1 / 25) := by
    have h := Real.add_one_le_exp (-1 / 25 : ℝ)
    linarith
  have hBase : (9 / 10 : ℝ) * (101 / 100 : ℝ) ≤
      ((977 / 1000 : ℝ) * (99 / 100 : ℝ)) * Real.exp (-1 / 25) := by
    calc
      _ ≤ ((977 / 1000 : ℝ) * (99 / 100 : ℝ)) * (24 / 25 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by norm_num)
  calc
    _ = ((9 / 10 : ℝ) * (101 / 100 : ℝ)) * Real.exp (1 / 50) := by ring
    _ ≤ (((977 / 1000 : ℝ) * (99 / 100 : ℝ)) * Real.exp (-1 / 25)) * Real.exp (1 / 50) :=
      mul_le_mul_of_nonneg_right hBase (Real.exp_nonneg _)
    _ = ((977 / 1000 : ℝ) * (99 / 100 : ℝ)) * (Real.exp (-1 / 25) * Real.exp (1 / 50)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      norm_num
      ring

/-- A 0.977 value-retention bound for the actual constructed weighted polynomial
implies 0.9 retention of the true exponential weight at every comparison point. -/
theorem weighted_retention_of_polynomial_retention (g : Polynomial ℂ) (A : ℕ) (hA : 1 ≤ A)
    (c c0 z w : ℂ) (hc0 : ‖c0‖ ≤ (A : ℝ)) (hClose : ‖c0 - c‖ ≤ 1 / 100)
    (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hRetain : (977 / 1000 : ℝ) * ‖(g * weightPolynomial c0 (64 * A)).eval w‖ ≤
      ‖(g * weightPolynomial c0 (64 * A)).eval z‖) :
    (9 / 10 : ℝ) * ‖g.eval w * Complex.exp ((-c) * w)‖ ≤
      ‖g.eval z * Complex.exp ((-c) * z)‖ := by
  have hW := weighted_product_bounds g A hA c c0 w hc0 hClose hw
  have hZ := weighted_product_bounds g A hA c c0 z hc0 hClose hz
  have hPositive : 0 < ((101 / 100 : ℝ) * Real.exp (1 / 50)) := by positivity
  apply (mul_le_mul_iff_left₀ hPositive).mp
  calc
    _ = ((9 / 10 : ℝ) * ((101 / 100 : ℝ) * Real.exp (1 / 50))) *
        ‖g.eval w * Complex.exp ((-c) * w)‖ := by ring
    _ ≤ ((977 / 1000 : ℝ) * ((99 / 100 : ℝ) * Real.exp (-1 / 50))) *
        ‖g.eval w * Complex.exp ((-c) * w)‖ :=
      mul_le_mul_of_nonneg_right weighted_retention_margin (norm_nonneg _)
    _ = (977 / 1000 : ℝ) * (((99 / 100 : ℝ) * Real.exp (-1 / 50)) *
        ‖g.eval w * Complex.exp ((-c) * w)‖) := by ring
    _ ≤ (977 / 1000 : ℝ) * ‖(g * weightPolynomial c0 (64 * A)).eval w‖ :=
      mul_le_mul_of_nonneg_left hW.1 (by norm_num)
    _ ≤ ‖(g * weightPolynomial c0 (64 * A)).eval z‖ := hRetain
    _ ≤ ((101 / 100 : ℝ) * Real.exp (1 / 50)) * ‖g.eval z * Complex.exp ((-c) * z)‖ := hZ.2
    _ = _ := by ring

/-- Exact strict numerical margin appearing in the manuscript. -/
theorem weighted_retention_ratio_gt_nine_tenths :
    (9 / 10 : ℝ) < (977 / 1000 : ℝ) * (99 / 101 : ℝ) * Real.exp (-1 / 25) := by
  have hExp : (24 / 25 : ℝ) ≤ Real.exp (-1 / 25) := by
    have h := Real.add_one_le_exp (-1 / 25 : ℝ)
    linarith
  calc
    _ < (977 / 1000 : ℝ) * (99 / 101 : ℝ) * (24 / 25 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by norm_num)

/-- The source budget uses only absolute real and imaginary coordinates. -/
theorem coordinate_budget_bounds (A : ℕ) (c0 : ℂ)
    (hBudget : 1 + |c0.re| + |c0.im| ≤ (A : ℝ)) : 1 ≤ A ∧ ‖c0‖ ≤ (A : ℝ) := by
  constructor
  · have : (1 : ℝ) ≤ (A : ℝ) := by linarith [abs_nonneg c0.re, abs_nonneg c0.im]
    exact_mod_cast this
  · exact (Complex.norm_le_abs_re_add_abs_im c0).trans (by linarith)

end NLAExponentialWeightApproximation

end

/-! Actual ordinary Taylor coefficient program with exact recurrence, guards, frames and cost. -/

noncomputable section

namespace NLAExponentialWeightCoefficientProgram

open DeterministicSpectralRegularisation NLAExponentialWeightApproximation

/-- The exact coefficient sequence used by the field recurrence. -/
def taylorCoefficient (c0 : ℂ) (j : ℕ) : ℂ := (-c0) ^ j / (j.factorial : ℂ)

theorem taylorCoefficient_zero (c0 : ℂ) : taylorCoefficient c0 0 = 1 := by
  simp [taylorCoefficient]

theorem taylorCoefficient_succ (c0 : ℂ) (j : ℕ) :
    taylorCoefficient c0 (j + 1) =
      taylorCoefficient c0 j * (-c0) / ((j + 1 : ℕ) : ℂ) := by
  simp only [taylorCoefficient, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

def coefficientValue (s : MachineState) : ℂ := ⟨s.registers 0, s.registers 1⟩
def coefficientMultiplier (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩
def coefficientInput (s : MachineState) : ℂ := ⟨s.registers 20, s.registers 21⟩

/-- Fixed30-entry real-field program. Inputs A=index17, destination=index15,
c0=real20/21. It derives M=64A and K=M+1, returning K in index16. -/
def coefficientProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 8 64 3,
  .indexMul 0 17 8 4,
  .indexAdd 16 0 2 5,
  .indexAdd 0 16 1 6,
  .indexAdd 5 15 1 7,
  .indexLiteral 6 0 8,
  .literal 0 1 9,
  .literal 1 0 10,
  .literal 7 0 11,
  .sub 8 7 20 12,
  .sub 9 7 21 13,
  .indexBranchLT 6 0 14 29,
  .write 5 0 15,
  .indexAdd 5 5 2 16,
  .write 5 1 17,
  .indexAdd 5 5 2 18,
  .indexAdd 7 6 2 19,
  .indexToReal 2 7 20,
  .mul 3 0 8 21,
  .mul 4 1 9 22,
  .sub 3 3 4 23,
  .mul 4 0 9 24,
  .mul 5 1 8 25,
  .add 4 4 5 26,
  .div 0 3 2 27,
  .div 1 4 2 28,
  .indexAdd 6 6 2 13,
  .halt]

theorem coefficientProgram_length : coefficientProgram.length = 30 := by decide

def coefficientReady (s : MachineState) : MachineState :=
  {s with
    pc := 13
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.indices
        1 0) 2 1) 8 64) 0 (64 * s.indices 17)) 16 (64 * s.indices 17 + 1))
        0 (64 * s.indices 17 + 1)) 5 (s.indices 15)) 6 0
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update s.registers 0 1) 1 0) 7 0) 8 (-s.registers 20)) 9 (-s.registers 21)}

def coefficientStored (s : MachineState) : MachineState :=
  {s with
    pc := 18
    indices := Function.update s.indices 5 (s.indices 5 + 2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0))
      (s.indices 5 + 1) (s.registers 1)}

def coefficientDenominator (s : MachineState) : MachineState :=
  {s with
    pc := 20
    indices := Function.update s.indices 7 (s.indices 6 + s.indices 2)
    registers := Function.update s.registers 2 ((s.indices 6 + s.indices 2 : ℕ) : ℝ)}

def coefficientMultiplied (s : MachineState) : MachineState :=
  {s with
    pc := 26
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 3 (s.registers 0 * s.registers 8))
        4 (s.registers 1 * s.registers 9))
      3 (s.registers 0 * s.registers 8 - s.registers 1 * s.registers 9))
      4 (s.registers 0 * s.registers 9))
      5 (s.registers 1 * s.registers 8))
      4 (s.registers 0 * s.registers 9 + s.registers 1 * s.registers 8)}

def coefficientDivided (s : MachineState) : MachineState :=
  {s with
    pc := 28
    registers := Function.update (Function.update s.registers 0 (s.registers 3 / s.registers 2))
      1 (s.registers 4 / s.registers 2)}

def coefficientUpdated (s : MachineState) : MachineState :=
  coefficientDivided (coefficientMultiplied (coefficientDenominator s))

def coefficientBody (s : MachineState) : MachineState := coefficientUpdated (coefficientStored s)

theorem coefficient_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute coefficientProgram 13 s = some (coefficientReady s) := by
  simp [execute, step, coefficientProgram, hpc, coefficientReady, Nat.mul_comm]

theorem coefficient_store_execute (s : MachineState) (hpc : s.pc = 14) (hOne : s.indices 2 = 1) :
    execute coefficientProgram 4 s = some (coefficientStored s) := by
  simp [execute, step, coefficientProgram, hpc, hOne, coefficientStored,
    Function.update_idem, Nat.add_assoc]

theorem coefficient_denominator_execute (s : MachineState) (hpc : s.pc = 18) :
    execute coefficientProgram 2 s = some (coefficientDenominator s) := by
  simp [execute, step, coefficientProgram, hpc, coefficientDenominator]

theorem coefficient_multiply_execute (s : MachineState) (hpc : s.pc = 20) :
    execute coefficientProgram 6 s = some (coefficientMultiplied s) := by
  simp [execute, step, coefficientProgram, hpc, coefficientMultiplied]

theorem coefficient_divide_execute (s : MachineState) (hpc : s.pc = 26)
    (hDen : s.registers 2 ≠ 0) :
    execute coefficientProgram 2 s = some (coefficientDivided s) := by
  simp [execute, step, coefficientProgram, hpc, hDen, coefficientDivided]

/-- Both real divisions are guarded by the positive integer j+1; every integer
conversion and division is included in these ten executed instructions. -/
theorem coefficient_update_execute (s : MachineState) (hpc : s.pc = 18)
    (hOne : s.indices 2 = 1) :
    execute coefficientProgram 10 s = some (coefficientUpdated s) := by
  have hDenPos : 0 < (coefficientMultiplied (coefficientDenominator s)).registers 2 := by
    simp only [coefficientMultiplied, coefficientDenominator,
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), Function.update_self, hOne]
    positivity
  have hd := coefficient_denominator_execute s hpc
  have hm := coefficient_multiply_execute (coefficientDenominator s) rfl
  have hv := coefficient_divide_execute (coefficientMultiplied (coefficientDenominator s)) rfl hDenPos.ne'
  change execute coefficientProgram (2 + 6 + 2) s = _
  rw [execute_add, execute_add, hd, Option.bind_some, hm, Option.bind_some]
  exact hv

theorem coefficientUpdated_value (s : MachineState) :
    coefficientValue (coefficientUpdated s) =
      coefficientValue s * coefficientMultiplier s / ((s.indices 6 + s.indices 2 : ℕ) : ℂ) := by
  rw [Complex.div_natCast]
  apply Complex.ext <;>
    simp [coefficientValue, coefficientMultiplier, coefficientUpdated, coefficientDivided,
      coefficientMultiplied, coefficientDenominator, Complex.mul_re, Complex.mul_im]

theorem coefficient_body_execute (s : MachineState) (hpc : s.pc = 14) (hOne : s.indices 2 = 1) :
    execute coefficientProgram 14 s = some (coefficientBody s) := by
  have hs := coefficient_store_execute s hpc hOne
  have hu := coefficient_update_execute (coefficientStored s) rfl (by simpa [coefficientStored] using hOne)
  change execute coefficientProgram (4 + 10) s = _
  rw [execute_add, hs, Option.bind_some]
  exact hu

theorem coefficientBody_pc_update (s : MachineState) (pc : ℕ) :
    coefficientBody {s with pc := pc} = coefficientBody s := by cases s; rfl

theorem coefficientBody_value (s : MachineState) :
    coefficientValue (coefficientBody s) =
      coefficientValue s * coefficientMultiplier s / ((s.indices 6 + s.indices 2 : ℕ) : ℂ) := by
  rw [coefficientBody, coefficientUpdated_value]
  simp only [coefficientValue, coefficientMultiplier, coefficientStored,
    Function.update_of_ne (by decide : (6 : ℕ) ≠ 5),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 5)]

theorem coefficientBody_frame (s : MachineState) :
    (coefficientBody s).pc = 28 ∧
    (coefficientBody s).indices 5 = s.indices 5 + 2 ∧
    (coefficientBody s).indices 7 = s.indices 6 + s.indices 2 ∧
    (∀ k, k ≠ 5 → k ≠ 7 → (coefficientBody s).indices k = s.indices k) ∧
    (∀ k, 6 ≤ k → (coefficientBody s).registers k = s.registers k) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored]
  · simp [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored]
  · intro k hk5 hk7
    simp only [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored, Function.update_of_ne hk7, Function.update_of_ne hk5]
  · intro k hk
    simp only [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored]
    repeat rw [Function.update_of_ne (by omega)]

theorem coefficientBody_multiplier (s : MachineState) :
    coefficientMultiplier (coefficientBody s) = coefficientMultiplier s := by
  apply Complex.ext
  · exact (coefficientBody_frame s).2.2.2.2 8 (by omega)
  · exact (coefficientBody_frame s).2.2.2.2 9 (by omega)

theorem coefficientBody_memory_other (s : MachineState) (a : ℕ)
    (h0 : a ≠ s.indices 5) (h1 : a ≠ s.indices 5 + 1) :
    (coefficientBody s).memory a = s.memory a := by
  simp only [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
    coefficientDenominator, coefficientStored, Function.update_of_ne h1, Function.update_of_ne h0]

theorem coefficientBody_memory_values (s : MachineState) (v : ℂ) (hv : coefficientValue s = v) :
    (coefficientBody s).memory (s.indices 5) = v.re ∧
    (coefficientBody s).memory (s.indices 5 + 1) = v.im := by
  constructor
  · simpa [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored, coefficientValue] using congrArg Complex.re hv
  · simpa [coefficientBody, coefficientUpdated, coefficientDivided, coefficientMultiplied,
      coefficientDenominator, coefficientStored, coefficientValue] using congrArg Complex.im hv

structure CoefficientInvariant (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = 64 * A + 1
  outputCount : s.indices 16 = 64 * A + 1
  one : s.indices 2 = 1
  counter : s.indices 6 = j
  pointer : s.indices 5 = cb + 2 * j
  value : coefficientValue s = taylorCoefficient c0 j
  multiplier : coefficientMultiplier s = -c0
  metadata : ∀ k, 9 ≤ k → k ≠ 16 → s.indices k = initial.indices k
  registers : ∀ k, 10 ≤ k → s.registers k = initial.registers k
  values : ∀ i < j,
    s.memory (cb + 2 * i) = (taylorCoefficient c0 i).re ∧
    s.memory (cb + 2 * i + 1) = (taylorCoefficient c0 i).im
  outside : ∀ a, a < cb ∨ cb + 2 * j ≤ a → s.memory a = initial.memory a

theorem coefficientInvariant_pc (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) (pc : ℕ)
    (h : CoefficientInvariant A cb c0 initial j s) :
    CoefficientInvariant A cb c0 initial j {s with pc := pc} :=
  ⟨h.count, h.outputCount, h.one, h.counter, h.pointer, h.value, h.multiplier,
    h.metadata, h.registers, h.values, h.outside⟩

/-- The stored coefficients and every outside word are refined by an actual
four memory/address and ten recurrence instructions, before its increment. -/
theorem coefficientInvariant_next (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) (h : CoefficientInvariant A cb c0 initial j s) :
    CoefficientInvariant A cb c0 initial (j + 1) (countedLoopBump (coefficientBody s) 6 2 13) := by
  let next := countedLoopBump (coefficientBody s) 6 2 13
  have hf := coefficientBody_frame s
  have hIndex (k : ℕ) (hk : k ≠ 6) (hk5 : k ≠ 5) (hk7 : k ≠ 7) :
      next.indices k = s.indices k := by
    simp only [next, countedLoopBump, Function.update_of_ne hk]
    exact hf.2.2.2.1 k hk5 hk7
  have hOther (a : ℕ) (h0 : a ≠ cb + 2 * j) (h1 : a ≠ cb + 2 * j + 1) :
      (coefficientBody s).memory a = s.memory a := by
    apply coefficientBody_memory_other s a
    · rwa [h.pointer]
    · rwa [h.pointer]
  have hV := coefficientBody_memory_values s _ h.value
  rw [h.pointer] at hV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hIndex 0 (by omega) (by omega) (by omega)]
    exact h.count
  · rw [hIndex 16 (by omega) (by omega) (by omega)]
    exact h.outputCount
  · rw [hIndex 2 (by omega) (by omega) (by omega)]
    exact h.one
  · change (coefficientBody s).indices 6 + (coefficientBody s).indices 2 = j + 1
    rw [hf.2.2.2.1 6 (by omega) (by omega), hf.2.2.2.1 2 (by omega) (by omega),
      h.counter, h.one]
  · change Function.update (coefficientBody s).indices 6
      ((coefficientBody s).indices 6 + (coefficientBody s).indices 2) 5 = _
    rw [Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), hf.2.1, h.pointer]
    omega
  · change coefficientValue (coefficientBody s) = _
    rw [coefficientBody_value, h.value, h.multiplier, h.counter, h.one]
    exact (taylorCoefficient_succ c0 j).symm
  · change coefficientMultiplier (coefficientBody s) = _
    rw [coefficientBody_multiplier, h.multiplier]
  · intro k hk hk16
    rw [hIndex k (by omega) (by omega) (by omega)]
    exact h.metadata k hk hk16
  · intro k hk
    exact (hf.2.2.2.2 k (by omega)).trans (h.registers k hk)
  · intro i hi
    change (coefficientBody s).memory (cb + 2 * i) = (taylorCoefficient c0 i).re ∧
      (coefficientBody s).memory (cb + 2 * i + 1) = (taylorCoefficient c0 i).im
    by_cases hij : i < j
    · rw [hOther _ (by omega) (by omega), hOther _ (by omega) (by omega)]
      exact h.values i hij
    · have hij : i = j := by omega
      subst i
      exact hV
  · intro a ha
    change (coefficientBody s).memory a = initial.memory a
    rw [hOther a (by omega) (by omega)]
    exact h.outside a (by omega)

/-- Every iteration executes both guarded field divisions, not only an
abstract recurrence, and every loop-control instruction is charged. -/
theorem coefficient_loop (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (remaining j : ℕ) (s : MachineState) (hCount : j + remaining = 64 * A + 1)
    (hpc : s.pc = 13) (h : CoefficientInvariant A cb c0 initial j s) :
    ∃ final : MachineState,
      execute coefficientProgram (16 * remaining + 1) s = some final ∧
      final.pc = 29 ∧ CoefficientInvariant A cb c0 initial (64 * A + 1) final := by
  induction remaining generalizing j s with
  | zero =>
      have hj : j = 64 * A + 1 := by omega
      have hc := h.counter
      rw [hj] at h hc
      refine ⟨{s with pc := 29}, ?_, rfl, coefficientInvariant_pc _ _ _ _ _ _ _ h⟩
      simp [execute, step, coefficientProgram, hpc, h.count, hc]
  | succ remaining ih =>
      have hj : j < 64 * A + 1 := by omega
      let row := coefficientBody s
      let next := countedLoopBump row 6 2 13
      have heGuard : execute coefficientProgram 1 s = some {s with pc := 14} := by
        simp [execute, step, coefficientProgram, hpc, h.counter, h.count, hj]
      have heBody : execute coefficientProgram 14 {s with pc := 14} = some row := by
        simpa only [coefficientBody_pc_update] using
          coefficient_body_execute {s with pc := 14} rfl h.one
      have heIncrement : execute coefficientProgram 1 row = some next := by
        simp [execute, step, coefficientProgram, (coefficientBody_frame s).1,
          row, next, countedLoopBump]
      obtain ⟨final, he, hp, hi⟩ := ih (j + 1) next (by omega) rfl
        (coefficientInvariant_next A cb c0 initial j s h)
      refine ⟨final, ?_, hp, hi⟩
      have ht : 16 * (remaining + 1) + 1 = 1 + 14 + 1 + (16 * remaining + 1) := by omega
      rw [ht, execute_add, execute_add, execute_add, heGuard, Option.bind_some,
        heBody, Option.bind_some, heIncrement, Option.bind_some]
      exact he

theorem coefficientReady_invariant (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (hA : initial.indices 17 = A) (hBase : initial.indices 15 = cb)
    (hInput : coefficientInput initial = c0) :
    CoefficientInvariant A cb c0 initial 0 (coefficientReady initial) := by
  have hRe : initial.registers 20 = c0.re := congrArg Complex.re hInput
  have hIm : initial.registers 21 = c0.im := congrArg Complex.im hInput
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coefficientReady, hA]
  · simp [coefficientReady, hA]
  · simp [coefficientReady]
  · simp [coefficientReady]
  · simp [coefficientReady, hBase]
  · apply Complex.ext <;> simp [coefficientValue, coefficientReady, taylorCoefficient]
  · apply Complex.ext <;> simp [coefficientMultiplier, coefficientReady, hRe, hIm]
  · intro k hk hk16
    simp only [coefficientReady]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    simp only [coefficientReady]
    repeat rw [Function.update_of_ne (by omega)]
  · intro i hi
    omega
  · intro a ha
    rfl

/-- The degree and coefficient count are computed from A. The actual output
memory contains all coefficients of the constructed Taylor polynomial. -/
theorem coefficientProgram_correct (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hA : initial.indices 17 = A)
    (hBase : initial.indices 15 = cb) (hInput : coefficientInput initial = c0) :
    ∃ final : MachineState,
      execute coefficientProgram (16 * (64 * A + 1) + 14) initial = some final ∧
      Halted coefficientProgram final ∧ final.pc = 29 ∧
      final.indices 16 = 64 * A + 1 ∧ final.indices 0 = 64 * A + 1 ∧
      final.indices 5 = cb + 2 * (64 * A + 1) ∧ final.indices 17 = A ∧
      (∀ i ≤ 64 * A,
        final.memory (cb + 2 * i) = ((weightPolynomial c0 (64 * A)).coeff i).re ∧
        final.memory (cb + 2 * i + 1) = ((weightPolynomial c0 (64 * A)).coeff i).im) ∧
      (∀ a, a < cb ∨ cb + 2 * (64 * A + 1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ k, 9 ≤ k → k ≠ 16 → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  obtain ⟨final, he, hp, hi⟩ := coefficient_loop A cb c0 initial (64 * A + 1) 0
    (coefficientReady initial) (by omega) rfl
    (coefficientReady_invariant A cb c0 initial hA hBase hInput)
  refine ⟨final, ?_, ?_, hp, hi.outputCount, hi.count, hi.pointer, ?_, ?_,
    hi.outside, hi.metadata, hi.registers⟩
  · have ht : 16 * (64 * A + 1) + 14 = 13 + (16 * (64 * A + 1) + 1) := by omega
    rw [ht, execute_add, coefficient_setup_execute initial hpc, Option.bind_some]
    exact he
  · simp [Halted, coefficientProgram, hp]
  · exact (hi.metadata 17 (by omega) (by omega)).trans hA
  · intro i hiBound
    have hCoeff : (weightPolynomial c0 (64 * A)).coeff i = taylorCoefficient c0 i :=
      weightPolynomial_coeff c0 (64 * A) i hiBound
    rw [hCoeff]
    exact hi.values i (by omega)

theorem coefficient_cost_affine (A : ℕ) :
    16 * (64 * A + 1) + 14 ≤ 1054 * (A + 1) := by omega

theorem coefficient_cost_positive (A : ℕ) (hA : 1 ≤ A) :
    16 * (64 * A + 1) + 14 ≤ 1054 * A := by omega

/-- Arbitrary caller composition preserves the exact clock and table/data
frames; its replacement halt is fetched but remains unexecuted. -/
theorem coefficientProgram_in_caller (before after : Program) (stop : Instruction)
    (A cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hA : initial.indices 17 = A)
    (hBase : initial.indices 15 = cb) (hInput : coefficientInput initial = c0) :
    ∃ final : MachineState,
      execute (embedProgram before coefficientProgram after stop)
        (16 * (64 * A + 1) + 14) initial = some final ∧
      (embedProgram before coefficientProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 29 ∧
      final.indices 16 = 64 * A + 1 ∧ final.indices 0 = 64 * A + 1 ∧
      final.indices 5 = cb + 2 * (64 * A + 1) ∧ final.indices 17 = A ∧
      (∀ i ≤ 64 * A,
        final.memory (cb + 2 * i) = ((weightPolynomial c0 (64 * A)).coeff i).re ∧
        final.memory (cb + 2 * i + 1) = ((weightPolynomial c0 (64 * A)).coeff i).im) ∧
      (∀ a, a < cb ∨ cb + 2 * (64 * A + 1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ k, 9 ≤ k → k ≠ 16 → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, h16, h0, h5, h17, hv, hm, hi, hr⟩ :=
    coefficientProgram_correct A cb c0 source rfl hA hBase hInput
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, h16, h0, h5, h17, hv, hm, hi, hr⟩
  · have h := embedProgram_execute before coefficientProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before coefficientProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLAExponentialWeightCoefficientProgram

end

/-! Computed dyadic coordinate budget and connected Taylor coefficient program with no budget oracle. -/

noncomputable section

namespace NLADyadicWeightBudget

open DeterministicSpectralRegularisation NLAExponentialWeightCoefficientProgram
open scoped Classical

/-- Source budget, specified using only absolute real coordinates. -/
def coordinateBudget (c0 : ℂ) : ℝ := 1 + |c0.re| + |c0.im|

theorem coordinateBudget_one_le (c0 : ℂ) : 1 ≤ coordinateBudget c0 := by
  dsimp [coordinateBudget]
  linarith [abs_nonneg c0.re, abs_nonneg c0.im]

theorem budget_power_exists (c0 : ℂ) : ∃ k : ℕ, coordinateBudget c0 ≤ (2 : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (coordinateBudget c0) (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, hk.le⟩

/-- A proof-only termination index; the executed program computes A solely
by comparisons and simultaneous integer/field doubling. -/
def budgetExponent (c0 : ℂ) : ℕ := Nat.find (budget_power_exists c0)

theorem budgetExponent_spec (c0 : ℂ) : coordinateBudget c0 ≤ (2 : ℝ) ^ budgetExponent c0 :=
  Nat.find_spec (budget_power_exists c0)

theorem budgetExponent_before (c0 : ℂ) (j : ℕ) (hj : j < budgetExponent c0) :
    (2 : ℝ) ^ j < coordinateBudget c0 := by
  exact lt_of_not_ge (Nat.find_min (budget_power_exists c0) hj)

theorem budgetExponent_upper (c0 : ℂ) : (2 : ℝ) ^ budgetExponent c0 ≤ 2 * coordinateBudget c0 := by
  cases hk : budgetExponent c0 with
  | zero =>
      have hB := coordinateBudget_one_le c0
      simp only [pow_zero]
      linarith
  | succ j =>
      have hBefore := budgetExponent_before c0 j (by rw [hk]; omega)
      rw [pow_succ]
      nlinarith

theorem budget_cost_bound (k : ℕ) : 3 * k + 10 ≤ 13 * 2 ^ k := by
  have hk : k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Fixed15-entry program. Inputs c0=real20/21. Output A=index17 and real3;
all memory, every other index and all real registers≥5 are preserved. -/
def budgetProgram : Program := [
  .literal 4 0 1,
  .branchLT 20 4 2 3,
  .sub 1 4 20 4,
  .copy 1 20 4,
  .branchLT 21 4 5 6,
  .sub 2 4 21 7,
  .copy 2 21 7,
  .literal 3 1 8,
  .add 0 1 2 9,
  .add 0 0 3 10,
  .indexLiteral 17 1 11,
  .branchLT 3 0 12 14,
  .add 3 3 3 13,
  .indexAdd 17 17 17 11,
  .halt]

theorem budgetProgram_length : budgetProgram.length = 15 := by decide

def budgetAbsRe (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update s.registers 4 0) 1 |s.registers 20|}

def budgetAbsIm (s : MachineState) : MachineState :=
  {s with pc := 7, registers := Function.update s.registers 2 |s.registers 21|}

def budgetStarted (s : MachineState) : MachineState :=
  {s with
    pc := 11
    indices := Function.update s.indices 17 1
    registers := Function.update (Function.update s.registers 3 1) 0
      (s.registers 1 + s.registers 2 + 1)}

def budgetReady (s : MachineState) : MachineState := budgetStarted (budgetAbsIm (budgetAbsRe s))

def budgetDoubled (s : MachineState) : MachineState :=
  {s with
    pc := 11
    registers := Function.update s.registers 3 (s.registers 3 + s.registers 3)
    indices := Function.update s.indices 17 (s.indices 17 + s.indices 17)}

theorem budget_abs_re_execute (s : MachineState) (hpc : s.pc = 0) :
    execute budgetProgram 3 s = some (budgetAbsRe s) := by
  by_cases hNeg : s.registers 20 < 0
  · simp [execute, step, budgetProgram, hpc, budgetAbsRe, hNeg, abs_of_neg hNeg]
  · simp [execute, step, budgetProgram, hpc, budgetAbsRe, hNeg, abs_of_nonneg (le_of_not_gt hNeg)]

theorem budget_abs_im_execute (s : MachineState) (hpc : s.pc = 4) (hZero : s.registers 4 = 0) :
    execute budgetProgram 2 s = some (budgetAbsIm s) := by
  by_cases hNeg : s.registers 21 < 0
  · simp [execute, step, budgetProgram, hpc, hZero, budgetAbsIm, hNeg, abs_of_neg hNeg]
  · simp [execute, step, budgetProgram, hpc, hZero, budgetAbsIm, hNeg, abs_of_nonneg (le_of_not_gt hNeg)]

theorem budget_started_execute (s : MachineState) (hpc : s.pc = 7) :
    execute budgetProgram 4 s = some (budgetStarted s) := by
  simp [execute, step, budgetProgram, hpc, budgetStarted, Function.update_idem]

theorem budget_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute budgetProgram 9 s = some (budgetReady s) := by
  have hRe := budget_abs_re_execute s hpc
  have hIm := budget_abs_im_execute (budgetAbsRe s) rfl (by simp [budgetAbsRe])
  have hStart := budget_started_execute (budgetAbsIm (budgetAbsRe s)) rfl
  change execute budgetProgram (3 + 2 + 4) s = _
  rw [execute_add, execute_add, hRe, Option.bind_some, hIm, Option.bind_some]
  exact hStart

theorem budget_double_execute (s : MachineState) (hpc : s.pc = 12) :
    execute budgetProgram 2 s = some (budgetDoubled s) := by
  simp [execute, step, budgetProgram, hpc, budgetDoubled]

structure BudgetInvariant (c0 : ℂ) (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  budget : s.registers 0 = coordinateBudget c0
  realPower : s.registers 3 = (2 : ℝ) ^ j
  intPower : s.indices 17 = 2 ^ j
  memory : s.memory = initial.memory
  indices : ∀ k, k ≠ 17 → s.indices k = initial.indices k
  registers : ∀ k, 5 ≤ k → s.registers k = initial.registers k

theorem budgetInvariant_pc (c0 : ℂ) (initial : MachineState) (j : ℕ) (s : MachineState) (pc : ℕ)
    (h : BudgetInvariant c0 initial j s) : BudgetInvariant c0 initial j {s with pc := pc} :=
  ⟨h.budget, h.realPower, h.intPower, h.memory, h.indices, h.registers⟩

theorem budgetReady_invariant (c0 : ℂ) (initial : MachineState)
    (hInput : coefficientInput initial = c0) : BudgetInvariant c0 initial 0 (budgetReady initial) := by
  have hRe : initial.registers 20 = c0.re := congrArg Complex.re hInput
  have hIm : initial.registers 21 = c0.im := congrArg Complex.im hInput
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [budgetReady, budgetStarted, budgetAbsIm, budgetAbsRe, coordinateBudget, hRe, hIm]
    ring
  · simp [budgetReady, budgetStarted, budgetAbsIm, budgetAbsRe]
  · simp [budgetReady, budgetStarted, budgetAbsIm, budgetAbsRe]
  · intro k hk
    simp only [budgetReady, budgetStarted, budgetAbsIm, budgetAbsRe, Function.update_of_ne hk]
  · intro k hk
    simp only [budgetReady, budgetStarted, budgetAbsIm, budgetAbsRe]
    repeat rw [Function.update_of_ne (by omega)]

theorem budgetDoubled_pc_update (s : MachineState) (pc : ℕ) :
    budgetDoubled {s with pc := pc} = budgetDoubled s := by cases s; rfl

theorem budgetInvariant_next (c0 : ℂ) (initial : MachineState) (j : ℕ) (s : MachineState)
    (h : BudgetInvariant c0 initial j s) : BudgetInvariant c0 initial (j + 1) (budgetDoubled s) := by
  refine ⟨?_, ?_, ?_, h.memory, ?_, ?_⟩
  · simpa [budgetDoubled] using h.budget
  · change s.registers 3 + s.registers 3 = (2 : ℝ) ^ (j + 1)
    rw [h.realPower, pow_succ]
    ring
  · change s.indices 17 + s.indices 17 = 2 ^ (j + 1)
    rw [h.intPower, pow_succ]
    omega
  · intro k hk
    simpa only [budgetDoubled, Function.update_of_ne hk] using h.indices k hk
  · intro k hk
    simp only [budgetDoubled, Function.update_of_ne (by omega : k ≠ 3)]
    exact h.registers k hk

/-- The least-power index proves halting of the concrete comparison loop;
no such index or budget witness is supplied to the final program theorem. -/
theorem budget_loop (c0 : ℂ) (initial : MachineState) (remaining j : ℕ) (s : MachineState)
    (hCount : j + remaining = budgetExponent c0) (hpc : s.pc = 11)
    (h : BudgetInvariant c0 initial j s) :
    ∃ final : MachineState,
      execute budgetProgram (3 * remaining + 1) s = some final ∧
      final.pc = 14 ∧ BudgetInvariant c0 initial (budgetExponent c0) final := by
  induction remaining generalizing j s with
  | zero =>
      have hj : j = budgetExponent c0 := by omega
      rw [hj] at h
      have hStop : ¬s.registers 3 < s.registers 0 := by
        rw [h.realPower, h.budget]
        exact not_lt_of_ge (budgetExponent_spec c0)
      refine ⟨{s with pc := 14}, ?_, rfl, budgetInvariant_pc _ _ _ _ _ h⟩
      simp [execute, step, budgetProgram, hpc, hStop]
  | succ remaining ih =>
      have hj : j < budgetExponent c0 := by omega
      have hGo : s.registers 3 < s.registers 0 := by
        rw [h.realPower, h.budget]
        exact budgetExponent_before c0 j hj
      have heGuard : execute budgetProgram 1 s = some {s with pc := 12} := by
        simp [execute, step, budgetProgram, hpc, hGo]
      have heDouble : execute budgetProgram 2 {s with pc := 12} = some (budgetDoubled s) := by
        simpa only [budgetDoubled_pc_update] using budget_double_execute {s with pc := 12} rfl
      obtain ⟨final, he, hp, hi⟩ := ih (j + 1) (budgetDoubled s) (by omega) rfl
        (budgetInvariant_next c0 initial j s h)
      refine ⟨final, ?_, hp, hi⟩
      have ht : 3 * (remaining + 1) + 1 = 1 + 2 + (3 * remaining + 1) := by omega
      rw [ht, execute_add, execute_add, heGuard, Option.bind_some, heDouble, Option.bind_some]
      exact he

/-- Actual source-budget selection from c0's real coordinates. The integer
power of two, field copy, budget inequalities and exact clock are all derived. -/
theorem budgetProgram_correct (c0 : ℂ) (initial : MachineState) (hpc : initial.pc = 0)
    (hInput : coefficientInput initial = c0) :
    ∃ (A k : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute budgetProgram (3 * k + 10) initial = some final ∧
      Halted budgetProgram final ∧ final.pc = 14 ∧ final.indices 17 = A ∧
      final.registers 3 = (A : ℝ) ∧ final.registers 0 = coordinateBudget c0 ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      3 * k + 10 ≤ 13 * A ∧ final.memory = initial.memory ∧
      (∀ i, i ≠ 17 → final.indices i = initial.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = initial.registers i) := by
  let k := budgetExponent c0
  obtain ⟨final, he, hp, hi⟩ := budget_loop c0 initial k 0 (budgetReady initial) (by omega) rfl
    (budgetReady_invariant c0 initial hInput)
  refine ⟨2 ^ k, k, final, rfl, ?_, ?_, hp, hi.intPower, ?_, hi.budget,
    Nat.one_le_two_pow, ?_, ?_, budget_cost_bound k, hi.memory, hi.indices, hi.registers⟩
  · have ht : 3 * k + 10 = 9 + (3 * k + 1) := by omega
    rw [ht, execute_add, budget_setup_execute initial hpc, Option.bind_some]
    exact he
  · simp [Halted, budgetProgram, hp]
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hi.realPower
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using budgetExponent_spec c0
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using budgetExponent_upper c0

/-- Actual caller interface, retaining every non-output index and all input
coordinates. The replacement stop is reached and fetched without execution. -/
theorem budgetProgram_in_caller (before after : Program) (stop : Instruction)
    (c0 : ℂ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hInput : coefficientInput initial = c0) :
    ∃ (A k : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute (embedProgram before budgetProgram after stop) (3 * k + 10) initial = some final ∧
      (embedProgram before budgetProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 14 ∧ final.indices 17 = A ∧
      final.registers 3 = (A : ℝ) ∧ final.registers 0 = coordinateBudget c0 ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      3 * k + 10 ≤ 13 * A ∧ final.memory = initial.memory ∧
      (∀ i, i ≠ 17 → final.indices i = initial.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨A, k, result, hPow, he, hh, hp, h17, h3, h0, hPos, hLower, hUpper, hCost, hm, hi, hr⟩ :=
    budgetProgram_correct c0 source rfl hInput
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨A, k, relocateState before.length result, hPow, ?_, ?_, ?_,
    h17, h3, h0, hPos, hLower, hUpper, hCost, hm, hi, hr⟩
  · have h := embedProgram_execute before budgetProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before budgetProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

/-- The only extra continuation sets irrelevant scratch index0 and transfers
control; it is executed and charged before the coefficient subroutine. -/
def budgetPrelude : Program :=
  budgetProgram.map (relocateInstruction 0 (.indexLiteral 0 0 15))

def weightPreprocessProgram : Program := embedProgram budgetPrelude coefficientProgram [] .halt

theorem budgetPrelude_length : budgetPrelude.length = 15 := by decide
theorem weightPreprocessProgram_length : weightPreprocessProgram.length = 45 := by decide

theorem weightPreprocess_as_budgetEmbedding :
    weightPreprocessProgram = embedProgram [] budgetProgram
      (coefficientProgram.map (relocateInstruction 15 .halt)) (.indexLiteral 0 0 15) := by
  simp [weightPreprocessProgram, budgetPrelude, embedProgram, budgetProgram_length]

/-- End-to-end actual weight preprocessing from c0 alone: derive the dyadic
budget, compute its degree/count and write every true Taylor coefficient.
No A, logarithm, factorial, coefficient table or budget oracle is supplied. -/
theorem weightPreprocessProgram_correct (cb : ℕ) (c0 : ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 15 = cb)
    (hInput : coefficientInput initial = c0) :
    ∃ (A k : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute weightPreprocessProgram (3 * k + 16 * (64 * A + 1) + 25) initial = some final ∧
      Halted weightPreprocessProgram final ∧ final.pc = 44 ∧
      final.indices 17 = A ∧ final.indices 16 = 64 * A + 1 ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      3 * k + 16 * (64 * A + 1) + 25 ≤ 1068 * A ∧
      (∀ i ≤ 64 * A,
        final.memory (cb + 2 * i) = ((NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff i).re ∧
        final.memory (cb + 2 * i + 1) = ((NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff i).im) ∧
      (∀ a, a < cb ∨ cb + 2 * (64 * A + 1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 9 ≤ i → i ≠ 16 → i ≠ 17 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨A, k, selected, hPow, heSelect, hAt, hp, h17, h3, h0, hPos, hLower, hUpper, hCost, hm, hi, hr⟩ :=
    budgetProgram_in_caller [] (coefficientProgram.map (relocateInstruction 15 .halt))
      (.indexLiteral 0 0 15) c0 initial hpc hInput
  have heBudget : execute weightPreprocessProgram (3 * k + 10) initial = some selected := by
    rw [weightPreprocess_as_budgetEmbedding]
    exact heSelect
  have hAtBudget : weightPreprocessProgram[selected.pc]? = some (.indexLiteral 0 0 15) := by
    rw [weightPreprocess_as_budgetEmbedding]
    exact hAt
  let bridge : MachineState :=
    {selected with pc := 15, indices := Function.update selected.indices 0 0}
  have heContinue : execute weightPreprocessProgram 1 selected = some bridge := by
    simp [execute, step, hAtBudget, bridge]
  have hBridgeA : bridge.indices 17 = A := by simpa [bridge] using h17
  have hBridgeBase : bridge.indices 15 = cb := by
    change Function.update selected.indices 0 0 15 = cb
    rw [Function.update_of_ne (by decide : (15 : ℕ) ≠ 0), hi 15 (by omega), hBase]
  have hBridgeInput : coefficientInput bridge = c0 := by
    apply Complex.ext
    · change selected.registers 20 = c0.re
      rw [hr 20 (by omega)]
      exact congrArg Complex.re hInput
    · change selected.registers 21 = c0.im
      rw [hr 21 (by omega)]
      exact congrArg Complex.im hInput
  obtain ⟨final, heCoef, hAtCoef, hpCoef, h16, hCount, hEnd, hAOut, hValues, hMemory, hIndices, hRegisters⟩ :=
    coefficientProgram_in_caller budgetPrelude [] .halt A cb c0 bridge rfl
      hBridgeA hBridgeBase hBridgeInput
  change execute weightPreprocessProgram (16 * (64 * A + 1) + 14) bridge = some final at heCoef
  change weightPreprocessProgram[final.pc]? = some .halt at hAtCoef
  refine ⟨A, k, final, hPow, ?_, hAtCoef, ?_, hAOut, h16, hPos, hLower, hUpper, ?_, hValues, ?_, ?_, ?_⟩
  · have ht : 3 * k + 16 * (64 * A + 1) + 25 =
        (3 * k + 10) + 1 + (16 * (64 * A + 1) + 14) := by omega
    rw [ht, execute_add, execute_add, heBudget, Option.bind_some, heContinue, Option.bind_some]
    exact heCoef
  · simpa only [budgetPrelude_length] using hpCoef
  · have hCoefCost := coefficient_cost_positive A hPos
    omega
  · intro a ha
    exact (hMemory a ha).trans (congrFun hm a)
  · intro i hi9 hi16 hi17
    rw [hIndices i hi9 hi16]
    change Function.update selected.indices 0 0 i = initial.indices i
    rw [Function.update_of_ne (by omega), hi i hi17]
  · intro i hi10
    exact (hRegisters i hi10).trans (hr i (by omega))

end NLADyadicWeightBudget

end

/-! Actual weighted polynomial trial radius, radial loss and all-trial retention. -/

noncomputable section

namespace NLAWeightedPhaseTrials

open Polynomial Complex Set Metric NLAPolynomialCircleBounds NLACirclePhaseSampling
open NLAScalarNodeAvoidance
open scoped Classical

def weightedDenominator (n J : ℕ) : ℝ := 1000 * (n : ℝ) * (J : ℝ)

def weightedTrial (n J : ℕ) (z₀ : ℂ) (j : ℕ) : ℂ :=
  z₀ * (trialScale (weightedDenominator n J) j : ℂ)

theorem denominator_bounds (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J) :
    1 ≤ weightedDenominator n J ∧ 4 * (n : ℝ) ≤ weightedDenominator n J := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hMul := mul_le_mul_of_nonneg_left hJR (show (0 : ℝ) ≤ n by positivity)
  dsimp only [weightedDenominator]
  constructor <;> nlinarith

theorem max_offset_eq (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J) :
    (2 * (n : ℝ)) / weightedDenominator n J = 1 / (500 * (J : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  dsimp only [weightedDenominator]
  field_simp <;> ring

theorem trial_offset_bounds (n J j : ℕ) (hn : 2 ≤ n) (hJ : 0 < J) (hj : j ≤ 2 * n) :
    0 ≤ (j : ℝ) / weightedDenominator n J ∧
      (j : ℝ) / weightedDenominator n J ≤ 1 / (500 * (J : ℝ)) := by
  have hd : 0 < weightedDenominator n J := lt_of_lt_of_le zero_lt_one (denominator_bounds n J hn hJ).1
  have hjR : (j : ℝ) ≤ 2 * n := by exact_mod_cast hj
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, ?_⟩
  exact (div_le_div_of_nonneg_right hjR hd.le).trans_eq (max_offset_eq n J hn hJ)

theorem trial_norm_and_distance (n J j : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (z₀ : ℂ) (hz₀ : ‖z₀‖ = 1) :
    ‖weightedTrial n J z₀ j‖ = 1 + (j : ℝ) / weightedDenominator n J ∧
      ‖weightedTrial n J z₀ j - z₀‖ = (j : ℝ) / weightedDenominator n J := by
  have hd : 0 < weightedDenominator n J := lt_of_lt_of_le zero_lt_one (denominator_bounds n J hn hJ).1
  have ho : 0 ≤ (j : ℝ) / weightedDenominator n J := div_nonneg (Nat.cast_nonneg _) hd.le
  constructor
  · rw [weightedTrial, norm_mul, hz₀, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ trialScale (weightedDenominator n J) j by dsimp [trialScale]; positivity)]
    rfl
  · have heq : weightedTrial n J z₀ j - z₀ =
        z₀ * (((j : ℝ) / weightedDenominator n J : ℝ) : ℂ) := by
      simp only [weightedTrial, trialScale, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [heq, norm_mul, hz₀, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ho]

/-- A strict numerical margin from the actual expanded radius. -/
theorem radial_loss_lt_three_thousandths (J : ℕ) (hJ : 0 < J) :
    ((J : ℝ) * (1 + 1 / (500 * (J : ℝ))) ^ J) * (1 / (500 * (J : ℝ))) < 3 / 1000 := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hu : 0 < 1 / (500 * (J : ℝ)) := by positivity
  have hId : (J : ℝ) * (1 / (500 * (J : ℝ))) = 1 / 500 := by field_simp
  have hBase : 1 + 1 / (500 * (J : ℝ)) ≤ Real.exp (1 / (500 * (J : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (500 * (J : ℝ)))]
  have hPower : (1 + 1 / (500 * (J : ℝ))) ^ J ≤ Real.exp (1 / 500) := by
    calc
      _ ≤ (Real.exp (1 / (500 * (J : ℝ)))) ^ J := pow_le_pow_left₀ (by positivity) hBase J
      _ = Real.exp ((J : ℝ) * (1 / (500 * (J : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (1 / 500) := by rw [hId]
  have hExp : Real.exp (1 / 500 : ℝ) < 3 / 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 500)
      (by norm_num : (1 / 500 : ℝ) < 1)
    norm_num at h ⊢
    linarith
  have hReorder : ((J : ℝ) * (1 + 1 / (500 * (J : ℝ))) ^ J) * (1 / (500 * (J : ℝ))) =
      (1 / 500 : ℝ) * (1 + 1 / (500 * (J : ℝ))) ^ J := by
    calc
      _ = ((J : ℝ) * (1 / (500 * (J : ℝ)))) * (1 + 1 / (500 * (J : ℝ))) ^ J := by ring
      _ = _ := by rw [hId]
  rw [hReorder]
  linarith

/-- The polynomial-product part of weighted phase selection. Its actual
circle bound and degree imply the derivative cap on the expanded disk. -/
theorem all_trials_retain (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (P : Polynomial ℂ) (hDegree : P.natDegree ≤ J) (M : ℝ) (hM : 0 ≤ M)
    (hCircle : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ M)
    (z₀ : ℂ) (hz₀ : ‖z₀‖ = 1) (hInitial : (49 / 50 : ℝ) * M ≤ ‖P.eval z₀‖) :
    ∀ j : ℕ, j ≤ 2 * n → (977 / 1000 : ℝ) * M ≤ ‖P.eval (weightedTrial n J z₀ j)‖ := by
  let u : ℝ := 1 / (500 * (J : ℝ))
  let R : ℝ := 1 + u
  let C : ℝ := (J : ℝ) * R ^ J * M
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hu : 0 < u := by dsimp [u]; positivity
  have hR : 0 < R := by dsimp [R]; linarith
  have hOuter : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ R ^ J * M := by
    intro z hz
    have he := circle_exterior P J hDegree 1 M (by norm_num) hCircle z
      (by rw [hz]; dsimp [R]; linarith)
    simpa only [div_one, hz] using he
  have hDeriv : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (fun w => P.eval w) z‖ ≤ C := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hb := disk_bernstein P J hDegree R (R ^ J * M) hR hOuter z hzR
    have hn : 0 ≤ (J : ℝ) * (R ^ J * M) := by positivity
    have hR1 : 1 ≤ R := by dsimp [R]; linarith
    have hd := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 1) hR1
    simpa only [Polynomial.deriv, div_one, C, mul_assoc] using hb.trans hd
  have hC : 0 ≤ C := by dsimp [C]; positivity
  intro j hj
  have ho := trial_offset_bounds n J j hn hJ hj
  have ht := trial_norm_and_distance n J j hn hJ z₀ hz₀
  have hzIn : z₀ ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, hz₀]
    dsimp [R]; linarith
  have htIn : weightedTrial n J z₀ j ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, ht.1]
    dsimp [R, u] at *
    linarith [ho.2]
  have hDiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ closedBall (0 : ℂ) R) => P.differentiableAt) hDeriv
    (convex_closedBall (0 : ℂ) R) hzIn htIn
  have hLoss : C * u ≤ (3 / 1000 : ℝ) * M := by
    have hNum := mul_le_mul_of_nonneg_right (radial_loss_lt_three_thousandths J hJ).le hM
    simpa only [C, R, u] using (show ((J : ℝ) * (1 + 1 / (500 * (J : ℝ))) ^ J * M) *
      (1 / (500 * (J : ℝ))) ≤ (3 / 1000 : ℝ) * M by nlinarith [hNum])
  have hError : ‖P.eval (weightedTrial n J z₀ j) - P.eval z₀‖ ≤ (3 / 1000 : ℝ) * M := by
    rw [ht.2] at hDiff
    exact (hDiff.trans (mul_le_mul_of_nonneg_left ho.2 hC)).trans hLoss
  have hTri := norm_le_norm_sub_add (P.eval z₀) (P.eval (weightedTrial n J z₀ j))
  rw [norm_sub_rev] at hTri
  linarith

theorem polynomial_node_avoidance (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (p q : Polynomial ℂ) (nodes : Finset ℂ) (hCard : nodes.card ≤ n)
    (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0) (r : ℝ) (z₀ : ℂ) :
    ∃ j : ℕ, j ≤ 2 * n ∧ ∀ ξ ∈ nodes,
      ‖p.eval ξ‖ / (65536 * (n : ℝ) * (J : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * weightedTrial n J z₀ j) * q).eval ξ‖ := by
  have hd := denominator_bounds n J hn hJ
  have hc : Fintype.card nodes ≤ n := by simpa only [Fintype.card_coe] using hCard
  obtain ⟨j, hj⟩ := exists_trial_for_finite_nodes n (weightedDenominator n J) hd.1 hd.2 hc
    (fun ξ : nodes => p.eval ξ.val) (fun ξ : nodes => (r : ℂ) * z₀ * q.eval ξ.val)
    (fun ξ => hNodes ξ.val ξ.property)
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩
  intro ξ hξ
  have hs := hj (⟨ξ, hξ⟩ : nodes)
  have hEq : (p - Polynomial.C ((r : ℂ) * weightedTrial n J z₀ j.val) * q).eval ξ =
      trialValue (weightedDenominator n J) j.val (p.eval ξ) ((r : ℂ) * z₀ * q.eval ξ) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, weightedTrial, trialValue]
    ring
  rw [hEq]
  apply le_trans _ hs
  dsimp only [trialThreshold, weightedDenominator]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  nlinarith

end NLAWeightedPhaseTrials

end

/-! Actual weighted polynomial phase and node-safe choice with all analytic witnesses discharged. -/

noncomputable section

namespace NLAWeightedPhaseChoice

open Polynomial Complex Set Metric NLACirclePhaseSampling NLAWeightedPhaseTrials
open scoped Classical

/-- Actual polynomial-product selection in the weighted phase proof. Both
the near-maximum sample and the simultaneous node-safe index are constructed.
No maximum, derivative cap or selected-index witness is supplied. -/
theorem exists_polynomial_phase_and_safe_trial
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (P p q : Polynomial ℂ) (hDegree : P.natDegree ≤ J)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (r : ℝ) :
    ∃ (k : Fin 4) (i : Fin (phaseMesh J + 1)) (j : ℕ), j ≤ 2 * n ∧
      (1 ≤ ‖weightedTrial n J (circleSample 1 (phaseMesh J) k i) j‖ ∧
        ‖weightedTrial n J (circleSample 1 (phaseMesh J) k i) j‖ ≤ 1 + 1 / (500 * (J : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 → (977 / 1000 : ℝ) * ‖P.eval w‖ ≤
        ‖P.eval (weightedTrial n J (circleSample 1 (phaseMesh J) k i) j)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (65536 * (n : ℝ) * (J : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * weightedTrial n J (circleSample 1 (phaseMesh J) k i) j) * q).eval ξ‖ := by
  obtain ⟨k, i, hNear⟩ := exists_near_max_sample P J hDegree 1 (by norm_num)
  let z₀ := circleSample 1 (phaseMesh J) k i
  have hz₀ : ‖z₀‖ = 1 := circleSample_norm 1 (by norm_num) _ k i
  obtain ⟨zMax, hzMax, hMax⟩ := exists_polynomial_circle_max P 1 (by norm_num)
  have hAll := all_trials_retain n J hn hJ P hDegree (‖P.eval zMax‖) (norm_nonneg _)
    hMax z₀ hz₀ (hNear zMax hzMax)
  obtain ⟨j, hj, hSafe⟩ := polynomial_node_avoidance n J hn hJ p q nodes hCard hNodes r z₀
  refine ⟨k, i, j, hj, ?_, ?_, hSafe⟩
  · have hNorm := (trial_norm_and_distance n J j hn hJ z₀ hz₀).1
    have hOffset := trial_offset_bounds n J j hn hJ hj
    constructor <;> rw [hNorm] <;> linarith
  · intro w hw
    exact (mul_le_mul_of_nonneg_left (hMax w hw)
      (by norm_num : (0 : ℝ) ≤ 977 / 1000)).trans (hAll j hj)

/-- Convenient source-facing existential endpoint. The selected field value
is explicitly one of the rationally generated grid points followed by a
permitted radial trial; no exponential evaluation occurs in the construction. -/
theorem exists_polynomial_phase_value
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (P p q : Polynomial ℂ) (hDegree : P.natDegree ≤ J)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (r : ℝ) :
    ∃ z : ℂ, (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 1 / (500 * (J : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 → (977 / 1000 : ℝ) * ‖P.eval w‖ ≤ ‖P.eval z‖) ∧
      (∀ ξ ∈ nodes, ‖p.eval ξ‖ / (65536 * (n : ℝ) * (J : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * z) * q).eval ξ‖) ∧
      ∃ (k : Fin 4) (i : Fin (phaseMesh J + 1)) (j : ℕ), j ≤ 2 * n ∧
        z = weightedTrial n J (circleSample 1 (phaseMesh J) k i) j := by
  obtain ⟨k, i, j, hj, hNorm, hRetain, hSafe⟩ :=
    exists_polynomial_phase_and_safe_trial n J hn hJ P p q hDegree nodes hCard hNodes r
  exact ⟨weightedTrial n J (circleSample 1 (phaseMesh J) k i) j,
    hNorm, hRetain, hSafe, k, i, j, hj, rfl⟩

end NLAWeightedPhaseChoice

end

/-! Actual exponential-weighted phase and source discriminant parameter existence. -/

noncomputable section

namespace NLAWeightedPhaseAssembly

open Polynomial Complex NLAWeightedPhaseChoice NLAExponentialWeightApproximation
open NLAParameterDiscriminantDegree
open scoped Classical

/-- Actual mathematical weighted phase and node choice. Taylor approximation,
finite-grid near-maximization and all-trial loss are proved by the imported
components; no corresponding certificate is an input to this endpoint. -/
theorem exists_weighted_phase_value
    (n A : ℕ) (hn : 2 ≤ n) (g p q : Polynomial ℂ) (hDegree : g.natDegree ≤ 2 * n)
    (c c₀ : ℂ) (hClose : ‖c₀ - c‖ ≤ 1 / 100)
    (hBudget : 1 + |c₀.re| + |c₀.im| ≤ (A : ℝ))
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0)
    (r : ℝ) :
    ∃ z : ℂ,
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 → (9 / 10 : ℝ) * ‖g.eval w * Complex.exp ((-c) * w)‖ ≤
        ‖g.eval z * Complex.exp ((-c) * z)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * z) * q).eval ξ‖ := by
  have hA := coordinate_budget_bounds A c₀ hBudget
  let J := 2 * n + 64 * A
  have hJ : 0 < J := by dsimp [J]; omega
  have hProduct := weighted_product_natDegree g (2 * n) A c₀ hDegree
  obtain ⟨z, hNorm, hRetain, hSafe, hMembership⟩ := exists_polynomial_phase_value n J hn hJ
    (g * weightPolynomial c₀ (64 * A)) p q hProduct nodes hCard hNodes r
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hRatio : 1 / (500 * (J : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 500 * J)).mpr
    linarith
  have hz : ‖z‖ ≤ 2 := by linarith [hNorm.2]
  refine ⟨z, hNorm, ?_, hSafe⟩
  intro w hw
  exact weighted_retention_of_polynomial_retention g A hA.1 c c₀ z w hA.2 hClose hz
    (by rw [hw]; norm_num) (hRetain w hw)

/-- The full mathematical weighted-phase conclusion for the actual
discriminant in the manuscript. The source simple-root and positive-radius
assumptions are retained. The dyadic-budget construction, executable
coefficient preparation and claimed fast operation count remain separate. -/
theorem actual_discriminant_weighted_parameter_choice
    (n A : ℕ) (hn : 2 ≤ n) (p q : Polynomial ℂ)
    (hp : p.Monic) (hpDegree : p.natDegree = n) (_hSimple : p.Separable)
    (hqDegree : q.natDegree < n) (r : ℝ) (_hr : 0 < r)
    (c c₀ : ℂ) (hClose : ‖c₀ - c‖ ≤ 1 / 100)
    (hBudget : 1 + |c₀.re| + |c₀.im| ≤ (A : ℝ))
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n) (hNodes : ∀ ξ ∈ nodes, p.eval ξ ≠ 0) :
    ∃ z : ℂ,
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
        (9 / 10 : ℝ) * ‖(p - Polynomial.C ((r : ℂ) * w) * q).discr * Complex.exp ((-c) * w)‖ ≤
          ‖(p - Polynomial.C ((r : ℂ) * z) * q).discr * Complex.exp ((-c) * z)‖) ∧
      ∀ ξ ∈ nodes, ‖p.eval ξ‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * z) * q).eval ξ‖ := by
  let qR := Polynomial.C (r : ℂ) * q
  have hqR : qR.natDegree < p.natDegree := by
    have hBound : qR.natDegree ≤ q.natDegree := by
      simpa only [qR, Polynomial.natDegree_C, zero_add] using
        Polynomial.natDegree_mul_le (p := Polynomial.C (r : ℂ)) (q := q)
    rw [hpDegree]
    exact hBound.trans_lt hqDegree
  let g := monicPencilDiscriminant p qR
  have hDegree : g.natDegree ≤ 2 * n := by
    have h := monicPencilDiscriminant_natDegree p qR hp hqR
    rw [hpDegree] at h
    exact h.trans (Nat.sub_le _ _)
  have hEval : ∀ z : ℂ, g.eval z = (p - Polynomial.C ((r : ℂ) * z) * q).discr := by
    intro z
    rw [show g = monicPencilDiscriminant p qR from rfl,
      monicPencilDiscriminant_eval p qR hp hqR]
    congr 1
    dsimp only [qR]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_comm z (r : ℂ)]
  obtain ⟨z, hNorm, hRetain, hSafe⟩ := exists_weighted_phase_value n A hn g p q hDegree
    c c₀ hClose hBudget nodes hCard hNodes r
  refine ⟨z, hNorm, ?_, hSafe⟩
  simpa only [hEval] using hRetain

end NLAWeightedPhaseAssembly

end

/-! Actual eigenbasis and exact inverse certificate from bare simple characteristic polynomial. -/

noncomputable section

namespace NLASimpleSpectrumCertificate

open Polynomial Matrix Module DeterministicSpectralRegularisation NLADegreeOneStationaryCount
open scoped BigOperators Classical

/-- A simple characteristic polynomial admits a full injective root list;
the fundamental theorem of algebra, not a spectral oracle, supplies it. -/
theorem exists_injective_charpoly_factorization {n : ℕ} (B : CMatrix n)
    (hSimple : B.charpoly.Separable) :
    ∃ eigenvals : Fin n → ℂ, Function.Injective eigenvals ∧
      B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i)) := by
  obtain ⟨eigenvals, hFactor⟩ := exists_charpoly_root_factorization B
  refine ⟨eigenvals, ?_, hFactor⟩
  apply Polynomial.separable_prod_X_sub_C_iff.mp
  rwa [← hFactor]

theorem exists_eigenvector_family {n : ℕ} (B : CMatrix n)
    (eigenvals : Fin n → ℂ)
    (hFactor : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i))) :
    ∃ v : Fin n → (Fin n → ℂ), ∀ i, Module.End.HasEigenvector B.toLin' (eigenvals i) (v i) := by
  have hEigen : ∀ i, Module.End.HasEigenvalue B.toLin' (eigenvals i) := by
    intro i
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly B.toLin' (eigenvals i)).mpr
    rw [Matrix.charpoly_toLin', hFactor]
    change (∏ j, (Polynomial.X - Polynomial.C (eigenvals j))).eval (eigenvals i) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  choose v hv using fun i => Module.End.HasEigenvalue.exists_hasEigenvector (hEigen i)
  exact ⟨v, hv⟩

/-- Mathematical exact diagonalization from bare characteristic separability.
No basis, inverse or eigenvector certificate is an input. No program/cost is
claimed by this noncomputable existence proof. -/
theorem exists_exact_simple_diagonalization {n : ℕ} (B : CMatrix n)
    (hSimple : B.charpoly.Separable) :
    ∃ (X W : CMatrix n) (eigenvals : Fin n → ℂ),
      X * W = 1 ∧ W * X = 1 ∧ B = X * Matrix.diagonal eigenvals * W ∧
        Function.Injective eigenvals := by
  obtain ⟨eigenvals, hInjective, hFactor⟩ := exists_injective_charpoly_factorization B hSimple
  obtain ⟨v, hv⟩ := exists_eigenvector_family B eigenvals hFactor
  have hIndependent : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' B.toLin' eigenvals hInjective v hv
  let b : Basis (Fin n) ℂ (Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hIndependent (by simp)
  have hb : ∀ j, b j = v j := by
    intro j
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hIndependent (by simp)) j
  let b₀ := Pi.basisFun ℂ (Fin n)
  let X : CMatrix n := b₀.toMatrix b
  let W : CMatrix n := b.toMatrix b₀
  have hXW : X * W = 1 := Basis.toMatrix_mul_toMatrix_flip b₀ b
  have hWX : W * X = 1 := Basis.toMatrix_mul_toMatrix_flip b b₀
  have hX : ∀ i j, X i j = v j i := by
    intro i j
    simp [X, b₀, Basis.toMatrix_apply, hb]
  have hBX : B * X = X * Matrix.diagonal eigenvals := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hv j).apply_eq_smul i
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Matrix.mul_apply, hX, mul_comm] using h
  refine ⟨X, W, eigenvals, hXW, hWX, ?_, hInjective⟩
  calc
    B = B * (X * W) := by rw [hXW, Matrix.mul_one]
    _ = X * Matrix.diagonal eigenvals * W := by rw [← Matrix.mul_assoc, hBX]

/-- The exact source collision certificate is constructible mathematically
from simple spectrum alone, for every supplied pair of directions. -/
theorem exists_simpleMatrixPencil {n : ℕ} (B : CMatrix n)
    (hSimple : B.charpoly.Separable) (u v : Fin n → ℂ) :
    ∃ D : SimpleMatrixPencil n, D.B = B ∧ D.u = u ∧ D.v = v := by
  obtain ⟨X, W, eigenvals, hXW, hWX, hB, hInjective⟩ :=
    exists_exact_simple_diagonalization B hSimple
  exact ⟨⟨B, X, W, eigenvals, hXW, hWX, hB, hInjective, u, v⟩, rfl, rfl, rfl⟩

end NLASimpleSpectrumCertificate

end

/-! Source collision and both Jensen bounds from bare separability without supplied eigenbasis or counting witnesses. -/

noncomputable section

namespace NLABareSimpleCollision

open Polynomial Complex Set Metric Real
open DeterministicSpectralRegularisation NLADegreeOneStationaryCount NLAMarkedIndexPartition
open NLAPolynomialDiskCount NLAJensenLayerCake NLAJensenMaximum NLASimpleSpectrumCertificate
open scoped BigOperators Classical Interval Matrix.Norms.L2Operator

/-- A mathematical choice of an exact certificate derived from bare simple
spectrum. It is never treated as an instruction or computational oracle. -/
def pencil {n : ℕ} (B : CMatrix n) (hSimple : B.charpoly.Separable)
    (u v : Fin n → ℂ) : SimpleMatrixPencil n :=
  Classical.choose (exists_simpleMatrixPencil B hSimple u v)

theorem pencil_fields {n : ℕ} (B : CMatrix n) (hSimple : B.charpoly.Separable)
    (u v : Fin n → ℂ) :
    (pencil B hSimple u v).B = B ∧ (pencil B hSimple u v).u = u ∧
      (pencil B hSimple u v).v = v :=
  Classical.choose_spec (exists_simpleMatrixPencil B hSimple u v)

/-- Actual source count from bare characteristic separability, with its
exact indexed eigensystem constructed rather than supplied. -/
theorem rank_one_collision_count {n : ℕ} (hn : 2 ≤ n) (B : CMatrix n)
    (hSimple : B.charpoly.Separable) (u v : Fin n → ℂ) (r : ℝ) (hr : 0 < r) :
    Nat.card (markedIndices (pencil B hSimple u v) r) ≤
      2 * closedRootCount (pencilDiscriminantPolynomial B u v) (2 * r) := by
  have hf := pencil_fields B hSimple u v
  simpa only [hf.1, hf.2.1, hf.2.2] using
    NLASourceCollision.rank_one_collision_count hn (pencil B hSimple u v) r hr

/-- Both actual Jensen conclusions of the source collision lemma require
only bare simple spectrum and the directions. No diagonalization, topology,
component-count, branch, or maximum witness is supplied. -/
theorem rank_one_discriminant_ascent {n : ℕ} (hn : 2 ≤ n) (B : CMatrix n)
    (hSimple : B.charpoly.Separable) (u v : Fin n → ℂ) (h : ℝ) (hh : 0 < h) :
    let D := pencil B hSimple u v
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * ‖projectorOverlap (basisProjector D.X D.W i) u v‖ /
      (8 * NLASpectralBounds.nearestGap D.eigenvals i))) ≤
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial B u v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial B u v).eval 0‖) / Real.log 2) ∧
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial B u v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial B u v).eval 0‖) / Real.log 2) ≤
      Real.log (circleMaximumNorm (fun z => (pencilDiscriminantPolynomial B u v).eval z) 0 h /
        ‖(pencilDiscriminantPolynomial B u v).eval 0‖) / Real.log 2 := by
  have hf := pencil_fields B hSimple u v
  simpa only [hf.1, hf.2.1, hf.2.2] using
    NLASourceCollision.rank_one_discriminant_ascent hn (pencil B hSimple u v) h hh

end NLABareSimpleCollision

end

/-! Actual polynomial spectral projector product and Euclidean operator-norm bounds. -/

noncomputable section

namespace NLAPolynomialProjectorBounds

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

def projectorFactor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (eigenvals i - eigenvals j)⁻¹ • (B - eigenvals j • 1)

def otherIndices {n : ℕ} (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => j ≠ i)

/-- The ordinary ordered product is defined even though matrices are not a
commutative monoid. Its factors are the actual spectral-projector factors. -/
def polynomialProjector {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  ((otherIndices i).map (projectorFactor B eigenvals i)).prod

theorem mem_otherIndices {n : ℕ} (i j : Fin n) : j ∈ otherIndices i ↔ j ≠ i := by
  simp [otherIndices]

theorem otherIndices_length_le {n : ℕ} (i : Fin n) : (otherIndices i).length ≤ n := by
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem inverse_gap_bound {n : ℕ} (eigenvals : Fin n → ℂ) (i j : Fin n)
    (H : ℝ) (hH : 0 < H) (hGap : H⁻¹ ≤ ‖eigenvals i - eigenvals j‖) :
    ‖(eigenvals i - eigenvals j)⁻¹‖ ≤ H := by
  have hPos := lt_of_lt_of_le (inv_pos.mpr hH) hGap
  rw [norm_inv]
  simpa only [inv_inv] using (inv_le_inv₀ hPos (inv_pos.mpr hH)).mpr hGap

theorem projectorFactor_norm_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i j : Fin n) (H : ℝ) (hH : 0 < H)
    (hB : ‖B‖ ≤ 2) (hEigen : ‖eigenvals j‖ ≤ 2)
    (hGap : H⁻¹ ≤ ‖eigenvals i - eigenvals j‖) :
    ‖projectorFactor B eigenvals i j‖ ≤ 4 * H := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have hInv := inverse_gap_bound eigenvals i j H hH hGap
  have hDifference : ‖B - eigenvals j • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 4 := by
    calc
      _ ≤ ‖B‖ + ‖eigenvals j • (1 : Matrix (Fin n) (Fin n) ℂ)‖ := norm_sub_le _ _
      _ = ‖B‖ + ‖eigenvals j‖ := by rw [norm_smul, norm_one, mul_one]
      _ ≤ 4 := by linarith
  rw [projectorFactor, norm_smul]
  exact (mul_le_mul hInv hDifference (norm_nonneg _) hH.le).trans_eq (by ring)

theorem list_product_norm_bound {n : ℕ} [Nonempty (Fin n)]
    (l : List (Matrix (Fin n) (Fin n) ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (hEntry : ∀ A ∈ l, ‖A‖ ≤ M) : ‖l.prod‖ ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons A l ih =>
    have hA : ‖A‖ ≤ M := hEntry A (by simp)
    have hl : ‖l.prod‖ ≤ M ^ l.length := ih (fun C hC => hEntry C (by simp [hC]))
    calc
      ‖(A :: l).prod‖ = ‖A * l.prod‖ := rfl
      _ ≤ ‖A‖ * ‖l.prod‖ := norm_mul_le _ _
      _ ≤ M * M ^ l.length := mul_le_mul hA hl (norm_nonneg _) hM
      _ = M ^ (A :: l).length := by simp only [List.length_cons, pow_succ]; ring

/-- Actual Euclidean operator cap for the full matrix-product projector.
The bound follows from the matrix norm, actual eigenvalue magnitudes and
actual reciprocal gap bounds, rather than an assumed projector bound. -/
theorem polynomialProjector_norm_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i : Fin n) (H : ℝ) (hH : 4 ≤ H)
    (hB : ‖B‖ ≤ 2) (hEigen : ∀ j, ‖eigenvals j‖ ≤ 2)
    (hGap : ∀ j, j ≠ i → H⁻¹ ≤ ‖eigenvals i - eigenvals j‖) :
    ‖polynomialProjector B eigenvals i‖ ≤ H ^ (2 * n) := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have hH0 : 0 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hFactor : ∀ A ∈ (otherIndices i).map (projectorFactor B eigenvals i), ‖A‖ ≤ 4 * H := by
    intro A hA
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    exact projectorFactor_norm_bound B eigenvals i j H (by linarith) hB (hEigen j)
      (hGap j ((mem_otherIndices i j).mp hj))
  have hNorm := list_product_norm_bound ((otherIndices i).map (projectorFactor B eigenvals i))
    (4 * H) (by positivity) hFactor
  change ‖polynomialProjector B eigenvals i‖ ≤ _ at hNorm
  simp only [List.length_map] at hNorm
  calc
    _ ≤ (4 * H) ^ (otherIndices i).length := hNorm
    _ ≤ (H ^ 2) ^ (otherIndices i).length :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ (H ^ 2) ^ n := pow_le_pow_right₀ (by nlinarith) (otherIndices_length_le i)
    _ = H ^ (2 * n) := (pow_mul H 2 n).symm

end NLAPolynomialProjectorBounds

end

/-! Actual polynomial projector identity and zero actions on all eigenvectors. -/

noncomputable section

namespace NLAPolynomialProjectorAction

open Matrix NLAPolynomialProjectorBounds
open scoped BigOperators Classical Matrix.Norms.L2Operator

theorem factor_mulVec_eigen {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i j k : Fin n) (x : Fin n → ℂ)
    (hEigen : B *ᵥ x = eigenvals k • x) :
    projectorFactor B eigenvals i j *ᵥ x =
      ((eigenvals k - eigenvals j) / (eigenvals i - eigenvals j)) • x := by
  rw [projectorFactor, Matrix.smul_mulVec, Matrix.sub_mulVec, hEigen,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul]
  congr 1
  simp only [div_eq_mul_inv, mul_comm]

theorem list_product_mulVec_eigen {n : ℕ} (l : List (Fin n))
    (M : Fin n → Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (x : Fin n → ℂ)
    (hEigen : ∀ j ∈ l, M j *ᵥ x = c j • x) :
    (l.map M).prod *ᵥ x = (l.map c).prod • x := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := hEigen j (by simp)
    have hl := ih (fun k hk => hEigen k (by simp [hk]))
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul, hj, smul_smul, mul_comm]

theorem polynomialProjector_mulVec_eigen {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i k : Fin n) (x : Fin n → ℂ)
    (hEigen : B *ᵥ x = eigenvals k • x) :
    polynomialProjector B eigenvals i *ᵥ x =
      ((otherIndices i).map (fun j => (eigenvals k - eigenvals j) /
        (eigenvals i - eigenvals j))).prod • x := by
  exact list_product_mulVec_eigen (otherIndices i) (projectorFactor B eigenvals i)
    (fun j => (eigenvals k - eigenvals j) / (eigenvals i - eigenvals j)) x
    (fun j _ => factor_mulVec_eigen B eigenvals i j k x hEigen)

theorem polynomialProjector_mulVec_own {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (hInjective : Function.Injective eigenvals)
    (i : Fin n) (x : Fin n → ℂ) (hEigen : B *ᵥ x = eigenvals i • x) :
    polynomialProjector B eigenvals i *ᵥ x = x := by
  have hFactors : ∀ j ∈ otherIndices i,
      projectorFactor B eigenvals i j *ᵥ x = (1 : ℂ) • x := by
    intro j hj
    rw [factor_mulVec_eigen B eigenvals i j i x hEigen]
    have hGap : eigenvals i - eigenvals j ≠ 0 :=
      sub_ne_zero.mpr (fun h => ((mem_otherIndices i j).mp hj) (hInjective h).symm)
    rw [div_self hGap]
  simpa [polynomialProjector] using list_product_mulVec_eigen (otherIndices i)
    (projectorFactor B eigenvals i) (fun _ => (1 : ℂ)) x hFactors

theorem polynomialProjector_mulVec_other {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (i k : Fin n) (hki : k ≠ i) (x : Fin n → ℂ)
    (hEigen : B *ᵥ x = eigenvals k • x) :
    polynomialProjector B eigenvals i *ᵥ x = 0 := by
  rw [polynomialProjector_mulVec_eigen B eigenvals i k x hEigen]
  have hZero : ((otherIndices i).map (fun j => (eigenvals k - eigenvals j) /
      (eigenvals i - eigenvals j))).prod = 0 := by
    apply List.prod_eq_zero_iff.mpr
    exact List.mem_map.mpr ⟨k, (mem_otherIndices i k).mpr hki, by simp⟩
  rw [hZero, zero_smul]

end NLAPolynomialProjectorAction

end

/-! Exact Euclidean norm of an ordinary bilinear column-row outer product. -/

noncomputable section

namespace NLAEuclideanOuterProduct

open Matrix
open scoped Matrix.Norms.L2Operator

theorem outerProduct_norm {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.vecMulVec (fun i => x i) (fun i => y i)‖ = ‖x‖ * ‖y‖ := by
  let yStar : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => star (y i))
  have hNorm : ‖yStar‖ = ‖y‖ := by
    simp [PiLp.norm_eq_of_L2, yStar]
  have hMatrix : Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ x yStar) =
      Matrix.vecMulVec (fun i => x i) (fun i => y i) := by
    convert InnerProductSpace.symm_toEuclideanLin_rankOne x yStar using 1
    ext a b
    simp [yStar, Matrix.vecMulVec_apply]
  rw [← hMatrix, Matrix.l2_opNorm_def]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change ‖InnerProductSpace.rankOne ℂ x yStar‖ = ‖x‖ * ‖y‖
  rw [InnerProductSpace.norm_rankOne, hNorm]

end NLAEuclideanOuterProduct

end

/-! Derived exact actual spectral projector and ordinary eigenvector pairing lower bound. -/

noncomputable section

namespace NLASpectralProjectorPairing

open Matrix Module Polynomial NLAPolynomialProjectorBounds NLAPolynomialProjectorAction
open NLAEuclideanOuterProduct
open scoped BigOperators Classical Matrix.Norms.L2Operator

theorem left_right_pairing_zero_of_distinct {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (α β : ℂ)
    (hLeft : y ᵥ* B = α • y) (hRight : B *ᵥ x = β • x) (hDistinct : α ≠ β) :
    y ⬝ᵥ x = 0 := by
  have hScalar : α * (y ⬝ᵥ x) = β * (y ⬝ᵥ x) := by
    calc
      _ = (α • y) ⬝ᵥ x := (smul_dotProduct α y x).symm
      _ = (y ᵥ* B) ⬝ᵥ x := by rw [hLeft]
      _ = y ⬝ᵥ (B *ᵥ x) := (Matrix.dotProduct_mulVec y B x).symm
      _ = _ := by rw [hRight, dotProduct_smul]; rfl
  have hZero : (α - β) * (y ⬝ᵥ x) = 0 := by rw [sub_mul, hScalar, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hDistinct)

/-- Existing Mathlib root/eigenvector independence and finite-dimensional
basis proofs, reused with a prescribed nonzero eigenvector at one index. -/
theorem exists_eigenbasis_containing {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (hInjective : Function.Injective eigenvals)
    (hFactor : B.charpoly = ∏ j, (Polynomial.X - Polynomial.C (eigenvals j)))
    (i : Fin n) (x : Fin n → ℂ) (hx : x ≠ 0) (hRight : B *ᵥ x = eigenvals i • x) :
    ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), b i = x ∧
      ∀ j, B *ᵥ b j = eigenvals j • b j := by
  have hEigen : ∀ j, Module.End.HasEigenvalue B.toLin' (eigenvals j) := by
    intro j
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly B.toLin' (eigenvals j)).mpr
    rw [Matrix.charpoly_toLin', hFactor]
    change (∏ k, (Polynomial.X - Polynomial.C (eigenvals k))).eval (eigenvals j) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose v hv using fun j => Module.End.HasEigenvalue.exists_hasEigenvector (hEigen j)
  let w := Function.update v i x
  have hw : ∀ j, Module.End.HasEigenvector B.toLin' (eigenvals j) (w j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [w, Function.update_self]
      exact ⟨Module.End.mem_eigenspace_iff.mpr hRight, hx⟩
    · simpa only [w, Function.update_of_ne hji] using hv j
  have hIndependent : LinearIndependent ℂ w :=
    Module.End.eigenvectors_linearIndependent' B.toLin' eigenvals hInjective w hw
  let b : Basis (Fin n) ℂ (Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' w hIndependent (by simp)
  have hb : ∀ j, b j = w j := by
    intro j
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' w hIndependent (by simp)) j
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    simp [w]
  · intro j
    simpa only [Matrix.toLin'_apply, hb] using (hw j).apply_eq_smul

/-- The actual full projector equals the left/right outer product after
multiplication by the genuine pairing. No nonzero pairing is assumed. -/
theorem outerProduct_eq_pairing_smul_projector {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (eigenvals : Fin n → ℂ)
    (hInjective : Function.Injective eigenvals)
    (hFactor : B.charpoly = ∏ j, (Polynomial.X - Polynomial.C (eigenvals j)))
    (i : Fin n) (x y : Fin n → ℂ) (hx : x ≠ 0)
    (hRight : B *ᵥ x = eigenvals i • x) (hLeft : y ᵥ* B = eigenvals i • y) :
    Matrix.vecMulVec x y = (y ⬝ᵥ x) • polynomialProjector B eigenvals i := by
  obtain ⟨b, hbi, hbEigen⟩ := exists_eigenbasis_containing B eigenvals hInjective hFactor i x hx hRight
  apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ]
    Module.End ℂ (Fin n → ℂ)).injective
  apply b.ext
  intro j
  change Matrix.vecMulVec x y *ᵥ b j = ((y ⬝ᵥ x) • polynomialProjector B eigenvals i) *ᵥ b j
  rw [Matrix.vecMulVec_mulVec, Matrix.smul_mulVec]
  by_cases hji : j = i
  · subst j
    rw [hbi, polynomialProjector_mulVec_own B eigenvals hInjective i x hRight]
    ext k
    simp [smul_eq_mul, mul_comm]
  · have hPair := left_right_pairing_zero_of_distinct B (b j) y (eigenvals i) (eigenvals j)
      hLeft (hbEigen j) (fun h => hji (hInjective h).symm)
    rw [hPair, polynomialProjector_mulVec_other B eigenvals i j hji (b j) (hbEigen j)]
    simp

/-- A genuine simple-spectrum pairing bound for arbitrary nonzero right
and left eigenvectors, derived from the actual polynomial projector cap.
All vector norms are Euclidean, and no desired pairing estimate is a premise. -/
theorem pairing_lower_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals : Fin n → ℂ) (hInjective : Function.Injective eigenvals)
    (hFactor : B.charpoly = ∏ j, (Polynomial.X - Polynomial.C (eigenvals j)))
    (i : Fin n) (x y : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0)
    (hRight : B *ᵥ (fun j => x j) = eigenvals i • (fun j => x j))
    (hLeft : (fun j => y j) ᵥ* B = eigenvals i • (fun j => y j))
    (H : ℝ) (hH : 4 ≤ H) (hB : ‖B‖ ≤ 2) (hEigen : ∀ j, ‖eigenvals j‖ ≤ 2)
    (hGap : ∀ j, j ≠ i → H⁻¹ ≤ ‖eigenvals i - eigenvals j‖) :
    (H ^ (2 * n))⁻¹ * ‖x‖ * ‖y‖ ≤ ‖(fun j => y j) ⬝ᵥ (fun j => x j)‖ := by
  have hx' : (fun j => x j) ≠ (0 : Fin n → ℂ) := by
    intro he
    apply hx
    ext j
    exact congrFun he j
  have hIdentity := outerProduct_eq_pairing_smul_projector B eigenvals hInjective hFactor i
    (fun j => x j) (fun j => y j) hx' hRight hLeft
  have hNorm : ‖x‖ * ‖y‖ =
      ‖(fun j => y j) ⬝ᵥ (fun j => x j)‖ * ‖polynomialProjector B eigenvals i‖ := by
    rw [← outerProduct_norm x y, hIdentity, norm_smul]
  have hCap := polynomialProjector_norm_bound B eigenvals i H hH hB hEigen hGap
  have hBound : ‖x‖ * ‖y‖ ≤ ‖(fun j => y j) ⬝ᵥ (fun j => x j)‖ * H ^ (2 * n) :=
    hNorm.trans_le (mul_le_mul_of_nonneg_left hCap (norm_nonneg _))
  have hPos : 0 < H ^ (2 * n) := pow_pos (by linarith) _
  have hDivide := (div_le_iff₀ hPos).mpr hBound
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDivide

end NLASpectralProjectorPairing

end

/-! Actual Graeffe repeated root squaring with full multiplicity, degree and monicity. -/

noncomputable section

namespace NLAGraeffeRootSquaring

open Polynomial
open scoped BigOperators

/-- Exact parity-contraction implementation of one normalized Graeffe step.
Only polynomial field arithmetic and even coefficient extraction occur. -/
def rootSquare (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C ((-1 : ℂ) ^ p.natDegree) *
    Polynomial.contract 2 (p * p.comp (-Polynomial.X))

theorem product_natDegree {n : ℕ} (roots : Fin n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (roots i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (roots i))]
  simp

theorem antipodal_substitution {n : ℕ} (roots : Fin n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (roots i))).comp (-Polynomial.X) =
      ∏ i, (-Polynomial.X - Polynomial.C (roots i)) := by
  rw [Polynomial.prod_comp]
  simp

/-- The product identity proves root squaring with multiplicity, including
zero roots; no branch of a square root is chosen. -/
theorem antipodal_product {n : ℕ} (roots : Fin n → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (roots i))) *
      (∏ i, (Polynomial.X - Polynomial.C (roots i))).comp (-Polynomial.X) =
    Polynomial.C ((-1 : ℂ) ^ n) * Polynomial.expand ℂ 2
      (∏ i, (Polynomial.X - Polynomial.C (roots i ^ 2))) := by
  rw [antipodal_substitution, ← Finset.prod_mul_distrib]
  have hPair (i : Fin n) :
      (Polynomial.X - Polynomial.C (roots i)) * (-Polynomial.X - Polynomial.C (roots i)) =
        Polynomial.C (-1 : ℂ) * Polynomial.expand ℂ 2
          (Polynomial.X - Polynomial.C (roots i ^ 2)) := by
    simp only [map_sub, map_pow, Polynomial.expand_X, Polynomial.expand_C,
      Polynomial.C_pow, map_neg, map_one]
    ring
  simp_rw [hPair]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod, map_pow]

theorem rootSquare_factorization {n : ℕ} (p : Polynomial ℂ) (roots : Fin n → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i))) :
    rootSquare p = ∏ i, (Polynomial.X - Polynomial.C (roots i ^ 2)) := by
  rw [rootSquare, hFactor, product_natDegree, antipodal_product,
    Polynomial.contract_mul_expand (by decide : (2 : ℕ) ≠ 0), Polynomial.contract_C]
  rw [← mul_assoc, ← Polynomial.C_mul]
  have hSign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  rw [hSign, Polynomial.C_1, one_mul]

theorem rootSquare_monic {n : ℕ} (p : Polynomial ℂ) (roots : Fin n → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i))) :
    (rootSquare p).Monic := by
  rw [rootSquare_factorization p roots hFactor]
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

theorem rootSquare_natDegree {n : ℕ} (p : Polynomial ℂ) (roots : Fin n → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i))) :
    (rootSquare p).natDegree = n := by
  rw [rootSquare_factorization p roots hFactor]
  exact product_natDegree _

def rootSquareIterate (p : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => p
  | k + 1 => rootSquare (rootSquareIterate p k)

/-- After k Graeffe steps the complete root multiset is raised to 2^k.
This is exact algebra, not a root-radius enclosure or a runtime claim. -/
theorem rootSquareIterate_factorization {n : ℕ} (p : Polynomial ℂ) (roots : Fin n → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i))) (k : ℕ) :
    rootSquareIterate p k = ∏ i, (Polynomial.X - Polynomial.C (roots i ^ (2 ^ k))) := by
  induction k with
  | zero => simpa only [rootSquareIterate, pow_zero, pow_one] using hFactor
  | succ k ih =>
    have h := rootSquare_factorization (rootSquareIterate p k)
      (fun i => roots i ^ (2 ^ k)) ih
    simpa only [rootSquareIterate, pow_succ, pow_mul] using h

end NLAGraeffeRootSquaring

end

/-! Actual coefficient residual and homotopy nearest-root radius including zero error; no bijective matching claim. -/

noncomputable section

namespace NLARootResidualCover

open Polynomial Complex
open scoped BigOperators Classical

def coefficientNorm (p : Polynomial ℂ) : ℝ := ∑ k ∈ p.support, ‖p.coeff k‖

def homotopyPolynomial (p q : Polynomial ℂ) (t : ℝ) : Polynomial ℂ :=
  p + Polynomial.C (t : ℂ) * (q - p)

theorem coefficientNorm_nonneg (p : Polynomial ℂ) : 0 ≤ coefficientNorm p := by
  exact Finset.sum_nonneg (fun k _ => norm_nonneg _)

theorem eval_norm_bound (p : Polynomial ℂ) (m : ℕ) (hDegree : p.natDegree ≤ m)
    (R : ℝ) (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p.eval z‖ ≤ coefficientNorm p * R ^ m := by
  rw [Polynomial.eval_eq_sum]
  change ‖∑ k ∈ p.support, p.coeff k * z ^ k‖ ≤ _
  calc
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ p.support, ‖p.coeff k‖ * R ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      have hkDegree : k ≤ m := (Polynomial.le_natDegree_of_ne_zero
        (Polynomial.mem_support_iff.mp hk)).trans hDegree
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg z) hz k).trans (pow_le_pow_right₀ hR hkDegree))
        (norm_nonneg _)
    _ = coefficientNorm p * R ^ m := by simp only [coefficientNorm, Finset.sum_mul]

theorem unit_root_product_lower_bound {m : ℕ} (p : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i)))
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (‖z‖ - 1) ^ m ≤ ‖p.eval z‖ := by
  rw [hFactor, Polynomial.eval_prod, norm_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hPair (i : Fin m) : ‖z‖ - 1 ≤ ‖z - roots i‖ := by
    have h := norm_le_norm_sub_add z (roots i)
    linarith [hRoots i]
  have hProd := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun _ : Fin m => ‖z‖ - 1) (g := fun i => ‖z - roots i‖)
    (fun _ _ => sub_nonneg.mpr hz) (fun i _ => hPair i)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hProd

theorem root_homotopy_residual_bound (p q : Polynomial ℂ) (t : ℝ)
    (ht : 0 ≤ t) (htOne : t ≤ 1) (z : ℂ) (hRoot : (homotopyPolynomial p q t).eval z = 0) :
    ‖p.eval z‖ ≤ ‖(q - p).eval z‖ := by
  have hEq : p.eval z = -((t : ℂ) * (q - p).eval z) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [homotopyPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hRoot
  rw [hEq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  nlinarith [norm_nonneg ((q - p).eval z)]

/-- All roots of the entire coefficient homotopy stay strictly inside the
radius-two disk. This follows directly from the product/residual inequalities;
no Rouché or root-motion certificate is assumed. -/
theorem homotopy_root_norm_lt_two {m : ℕ} (p q : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i)))
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hResidualDegree : (q - p).natDegree ≤ m)
    (e : ℝ) (hResidual : coefficientNorm (q - p) ≤ e) (hSmall : e < ((2 : ℝ) ^ m)⁻¹)
    (t : ℝ) (ht : 0 ≤ t) (htOne : t ≤ 1) (z : ℂ)
    (hRoot : (homotopyPolynomial p q t).eval z = 0) : ‖z‖ < 2 := by
  by_contra hz
  have hzTwo : 2 ≤ ‖z‖ := le_of_not_gt hz
  have hzOne : 1 ≤ ‖z‖ := by linarith
  have hLower := unit_root_product_lower_bound p roots hFactor hRoots z hzOne
  have hUpper := root_homotopy_residual_bound p q t ht htOne z hRoot
  have hEval := eval_norm_bound (q - p) m hResidualDegree (‖z‖) hzOne z le_rfl
  have hResidualEval : ‖(q - p).eval z‖ ≤ e * ‖z‖ ^ m :=
    hEval.trans (mul_le_mul_of_nonneg_right hResidual (pow_nonneg (norm_nonneg _) _))
  have hStrict : e * ‖z‖ ^ m < (‖z‖ - 1) ^ m := by
    calc
      _ < ((2 : ℝ) ^ m)⁻¹ * ‖z‖ ^ m :=
        mul_lt_mul_of_pos_right hSmall (pow_pos (by linarith : 0 < ‖z‖) _)
      _ = (‖z‖ / 2) ^ m := by rw [div_pow, div_eq_mul_inv]; ring
      _ ≤ (‖z‖ - 1) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  linarith

theorem homotopy_root_product_upper {m : ℕ} (p q : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i)))
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hResidualDegree : (q - p).natDegree ≤ m)
    (e : ℝ) (hResidual : coefficientNorm (q - p) ≤ e) (hSmall : e < ((2 : ℝ) ^ m)⁻¹)
    (t : ℝ) (ht : 0 ≤ t) (htOne : t ≤ 1) (z : ℂ)
    (hRoot : (homotopyPolynomial p q t).eval z = 0) : ‖p.eval z‖ ≤ (2 : ℝ) ^ m * e := by
  have hz := homotopy_root_norm_lt_two p q roots hFactor hRoots hResidualDegree e hResidual hSmall t ht htOne z hRoot
  have hBound := eval_norm_bound (q - p) m hResidualDegree 2 (by norm_num) z hz.le
  exact (root_homotopy_residual_bound p q t ht htOne z hRoot).trans
    (hBound.trans (by nlinarith [mul_le_mul_of_nonneg_right hResidual (by positivity : (0 : ℝ) ≤ 2 ^ m)]))

/-- Every homotopy root lies near an actual root of p, including repeated
and zero roots. Matching with multiplicities is a separate next obligation. -/
theorem homotopy_root_cover {m : ℕ} (hm : 0 < m) (p q : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i)))
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hResidualDegree : (q - p).natDegree ≤ m)
    (e ρ : ℝ) (hρ : 0 ≤ ρ) (hResidual : coefficientNorm (q - p) ≤ e)
    (hSmall : e < ((2 : ℝ) ^ m)⁻¹) (hPower : (2 : ℝ) ^ m * e ≤ ρ ^ m)
    (t : ℝ) (ht : 0 ≤ t) (htOne : t ≤ 1) (z : ℂ)
    (hRoot : (homotopyPolynomial p q t).eval z = 0) :
    ∃ i : Fin m, ‖z - roots i‖ ≤ ρ := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun i => ‖z - roots i‖) Finset.univ_nonempty
  have hUpper := (homotopy_root_product_upper p q roots hFactor hRoots hResidualDegree
    e hResidual hSmall t ht htOne z hRoot).trans hPower
  have hLower : ‖z - roots i‖ ^ m ≤ ‖p.eval z‖ := by
    rw [hFactor, Polynomial.eval_prod, norm_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin m => ‖z - roots i‖) (g := fun j => ‖z - roots j‖)
      (fun _ _ => norm_nonneg _) (fun j _ => hMin j (Finset.mem_univ _))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  exact ⟨i, le_of_pow_le_pow_left₀ hm.ne' hρ (hLower.trans hUpper)⟩

theorem homotopy_root_cover_source_radius {m : ℕ} (hm : 0 < m)
    (p q : Polynomial ℂ) (roots : Fin m → ℂ)
    (hFactor : p = ∏ i, (Polynomial.X - Polynomial.C (roots i)))
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hResidualDegree : (q - p).natDegree ≤ m)
    (e : ℝ) (hResidual : coefficientNorm (q - p) ≤ e) (hSmall : e < ((2 : ℝ) ^ m)⁻¹)
    (t : ℝ) (ht : 0 ≤ t) (htOne : t ≤ 1) (z : ℂ)
    (hRoot : (homotopyPolynomial p q t).eval z = 0) :
    ∃ i : Fin m, ‖z - roots i‖ ≤ 2 * (e ^ ((m : ℝ)⁻¹)) := by
  have he : 0 ≤ e := (coefficientNorm_nonneg _).trans hResidual
  apply homotopy_root_cover hm p q roots hFactor hRoots hResidualDegree e _
    (by positivity) hResidual hSmall _ t ht htOne z hRoot
  rw [mul_pow, Real.rpow_inv_natCast_pow he hm.ne']

end NLARootResidualCover

end

/-! Full monic root lists and exact multiplicity-preserving permutation uniqueness. -/

noncomputable section

namespace NLARootConfiguration

open scoped BigOperators
open Polynomial

/-- Full root lists retain repetitions; no simplicity assumption is made.
The construction generalizes the existing charpoly root-list proof, using
Mathlib's algebraic closure and multiset enumeration interfaces. -/
theorem exists_monic_root_factorization {m : ℕ} (p : Polynomial ℂ)
    (hp : p.Monic) (hDegree : p.natDegree = m) :
    ∃ a : Fin m → ℂ, p = ∏ i, (X - C (a i)) := by
  classical
  let roots := p.roots
  have hCard : Fintype.card roots = m := by
    rw [Multiset.card_coe]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hDegree
  let e : Fin m ≃ roots := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => (e i : ℂ), ?_⟩
  calc
    p = (roots.map (fun z => X - C z)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = ∏ z : roots, (X - C (z : ℂ)) := by
      rw [← Multiset.map_univ roots (fun z => X - C z)]
      rfl
    _ = ∏ i : Fin m, (X - C (e i : ℂ)) :=
      e.prod_comp (fun z : roots => X - C (z : ℂ)) |>.symm

theorem indexed_product_roots {m : ℕ} (a : Fin m → ℂ) :
    (∏ i, (X - C (a i))).roots =
      (Finset.univ : Finset (Fin m)).val.map a := by
  classical
  rw [Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (a i))

theorem equal_products_equal_root_multisets {m : ℕ} (a b : Fin m → ℂ)
    (h : (∏ i, (X - C (a i))) = ∏ i, (X - C (b i))) :
    (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin m)).val.map b := by
  rw [← indexed_product_roots a, ← indexed_product_roots b, h]

theorem equal_multisets_equal_fiber_card {m : ℕ} (a b : Fin m → ℂ)
    (h : (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin m)).val.map b) (z : ℂ) :
    Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
  classical
  have hc := congrArg (Multiset.count z) h
  simp only [Multiset.count_map] at hc
  simpa only [Fintype.card_subtype, Finset.card_def, Finset.filter_val,
    eq_comm] using hc

/-- Equality of the full products provides an exact permutation, including
zero roots and repeated roots. This is an existence lemma, not an algorithm. -/
theorem equal_products_permutation {m : ℕ} (a b : Fin m → ℂ)
    (h : (∏ i, (X - C (a i))) = ∏ i, (X - C (b i))) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, b (e i) = a i := by
  classical
  let fiber : ∀ z : ℂ, {i // a i = z} ≃ {i // b i = z} := fun z =>
    Fintype.equivOfCardEq (equal_multisets_equal_fiber_card a b
      (equal_products_equal_root_multisets a b h) z)
  exact ⟨Equiv.ofFiberEquiv fiber, Equiv.ofFiberEquiv_map fiber⟩

end NLARootConfiguration

end

/-! Actual source resolvent accuracy: SourceResolventCaps. -/

noncomputable section

namespace NLASourceResolventCaps

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAResolventNormCaps NLAResolventCofactorCaps NLAAdjugateDifferentiation
open NLAResolventAdjugateDerivativeCaps
open scoped Matrix.Norms.L2Operator

theorem cast_le_fourth_power (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have h0 : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h := mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr hn)
      (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) + 1)))
    nlinarith

/-- The source's resolvent, small-matrix and adjugate upper caps follow from
actual matrix norms, reciprocal reference distances and root-disk radius. -/
theorem actual_source_local_upper_caps {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (μ z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hAway : ∀ i, μ ≠ eigenvals i) (hReference : ∀ i, ‖μ - eigenvals i‖⁻¹ ≤ H)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) :
    (∀ i, z ≠ eigenvals i) ∧ ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H ∧
      ‖rightSmall eigenvals z Q F S‖ ≤ H ^ 3 ∧
      ‖leftSmall eigenvals z Q F S‖ ≤ H ^ 3 ∧
      ‖rightSmallDerivative eigenvals z Q F S‖ ≤ H ^ 4 ∧
      ‖leftSmallDerivative eigenvals z Q F S‖ ≤ H ^ 4 ∧
      ‖(rightSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n) ∧
      ‖(leftSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n) ∧
      ‖adjugateDerivative (rightSmall eigenvals z Q F S) (rightSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n) ∧
      ‖adjugateDerivative (leftSmall eigenvals z Q F S) (leftSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n) := by
  have hHpos : 0 < H := by linarith
  have hN : (n : ℝ) ≤ H := (cast_le_fourth_power n).trans hnH
  have hPoles (i : Fin n) : H⁻¹ ≤ ‖μ - eigenvals i‖ := by
    have hGapPos : 0 < ‖μ - eigenvals i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hAway i))
    simpa only [inv_inv] using (inv_le_inv₀ hHpos (inv_pos.mpr hGapPos)).mpr (hReference i)
  obtain ⟨hR, hAwayZ⟩ := resolvent_norm_on_root_disk eigenvals μ z H hHpos hPoles hz
  have hSmall := small_matrix_norm_caps eigenvals z Q F S H hH hQ hS hF hR
  have hAdj := small_adjugate_norm_caps eigenvals z Q F S H hH hN hr hs hQ hS hF hR
  have hAdj' := actual_small_adjugate_derivative_caps eigenvals z Q F S H hH hN hr hs hQ hS hF hR
  exact ⟨hAwayZ, hR, hSmall.1, hSmall.2.1, hSmall.2.2.1, hSmall.2.2.2,
    hAdj.1, hAdj.2, hAdj'.1, hAdj'.2⟩

end NLASourceResolventCaps

end

/-! Actual source resolvent accuracy: PolynomialSpectralGapBounds. -/

noncomputable section

namespace NLAPolynomialSpectralGapBounds

open Matrix Polynomial Function DeterministicSpectralRegularisation
open NLAResolventVectorDifferentiation
open scoped BigOperators Matrix.Norms.L2Operator

theorem exists_simple_charpoly_factorization {n : ℕ} (B : CMatrix n)
    (hSimple : B.charpoly.Separable) :
    ∃ μ : Fin n → ℂ, B.charpoly = ∏ i, (X - C (μ i)) ∧ Injective μ := by
  obtain ⟨μ, hFactor⟩ := exists_charpoly_root_factorization B
  refine ⟨μ, hFactor, ?_⟩
  have hs : (∏ i, (X - C (μ i))).Separable := by rw [← hFactor]; exact hSimple
  exact hs.injective_of_prod_X_sub_C

theorem derivative_eval_prod_X_sub_C {n : ℕ} (μ : Fin n → ℂ) (i : Fin n) :
    (∏ j, (X - C (μ j))).derivative.eval (μ i) =
      ∏ j ∈ Finset.univ.erase i, (μ i - μ j) := by
  rw [Polynomial.derivative_prod_finset]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_one, mul_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
    simp
  · simp

theorem characteristic_derivative_norm_gap_bound {n : ℕ} (B : CMatrix n)
    (μ : Fin n → ℂ) (hFactor : B.charpoly = ∏ i, (X - C (μ i)))
    (hSimple : B.charpoly.Separable) (H : ℝ) (hH : 1 ≤ H)
    (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H) (i : Fin n) :
    H⁻¹ ^ (n - 1) ≤ ‖B.charpoly.derivative.eval (μ i)‖ := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hs : (∏ j, (X - C (μ j))).Separable := by rw [← hFactor]; exact hSimple
  have hInjective := hs.injective_of_prod_X_sub_C
  rw [hFactor, derivative_eval_prod_X_sub_C, norm_prod]
  have hProduct := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
    (f := fun _ : Fin n => H⁻¹) (g := fun j => ‖μ i - μ j‖)
    (fun _ _ => inv_nonneg.mpr hHpos.le) (by
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      have hGapPos : 0 < ‖μ i - μ j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
        intro he
        exact hji (hInjective he).symm))
      simpa only [inv_inv] using (inv_le_inv₀ hHpos (inv_pos.mpr hGapPos)).mpr (hGaps i j hji.symm))
  simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] using hProduct

theorem reference_characteristic_norm_bound {n : ℕ} (eigenvals : Fin n → ℂ) (μ : ℂ)
    (hμ : ‖μ‖ ≤ 2) (hReference : ∀ i, ‖eigenvals i‖ ≤ 2) :
    ‖(Matrix.diagonal eigenvals).charpoly.eval μ‖ ≤ (4 : ℝ) ^ n := by
  rw [characteristic_eval]
  have hDiagonal : μ • (1 : CMatrix n) - Matrix.diagonal eigenvals =
      Matrix.diagonal (fun i => μ - eigenvals i) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hDiagonal, Matrix.det_diagonal, norm_prod]
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i : Fin n => ‖μ - eigenvals i‖) (g := fun _ : Fin n => (4 : ℝ))
    (fun i _ => norm_nonneg (μ - eigenvals i)) (fun i _ =>
      (norm_sub_le μ (eigenvals i)).trans (by linarith [hReference i]))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end NLAPolynomialSpectralGapBounds

end

/-! Actual source resolvent accuracy: ResolventDeterminantDerivative. -/

noncomputable section

namespace NLAResolventDeterminantDerivative

open Matrix Polynomial Filter NLAResolventVectorAlgebra NLAMatrixJacobi
open NLAResolventVectorDifferentiation NLAPolynomialSpectralGapBounds
open scoped BigOperators Topology Matrix.Norms.L2Operator

def rightDetDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : ℂ :=
  ∑ i, ∑ j, (rightSmall eigenvals z Q F S).adjugate j i * rightSmallDerivative eigenvals z Q F S i j

def leftDetDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) : ℂ :=
  ∑ i, ∑ j, (leftSmall eigenvals z Q F S).adjugate j i * leftSmallDerivative eigenvals z Q F S i j

theorem polynomial_derivative_eq_factor_jacobi {r : ℕ}
    (A : ℂ → Matrix (Fin r) (Fin r) ℂ) (H : Matrix (Fin r) (Fin r) ℂ)
    (p d : Polynomial ℂ) (z : ℂ) (hSmall : (A z).det = 0)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (H i j) z)
    (hFactor : (fun w => d.eval w * (A w).det) =ᶠ[𝓝 z] (fun w => p.eval w)) :
    p.derivative.eval z = d.eval z * (∑ i, ∑ j, (A z).adjugate j i * H i j) := by
  have hDet := NLAMatrixJacobi.hasDerivAt_det A H z hA
  have hProduct := (d.hasDerivAt z).mul hDet
  simp only [hSmall, mul_zero, zero_add] at hProduct
  exact (p.hasDerivAt z).unique (hProduct.congr_of_eventuallyEq hFactor.symm)

theorem right_characteristic_derivative_factor {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i)
    (hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval z = 0) :
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.derivative.eval z =
      (Matrix.diagonal eigenvals).charpoly.eval z * rightDetDerivative eigenvals z Q F S := by
  have hSmall := (small_determinants_zero_at_eigenvalue eigenvals z Q F S hAway
    (by simpa only [characteristic_eval] using hRoot)).1
  apply polynomial_derivative_eq_factor_jacobi (fun w => rightSmall eigenvals w Q F S)
    (rightSmallDerivative eigenvals z Q F S)
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly (Matrix.diagonal eigenvals).charpoly z
    hSmall (hasDerivAt_rightSmall_entry eigenvals z Q F S hAway)
  filter_upwards [eventually_away_from_reference eigenvals z hAway] with w hw
  rw [characteristic_eval, characteristic_eval]
  exact (characteristic_factorisation eigenvals w Q F S hw).symm

theorem inverse_power_weaken (H : ℝ) (hH : 1 ≤ H) (n : ℕ) :
    H⁻¹ ^ n ≤ H⁻¹ ^ (n - 1) := by
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have h := (inv_le_inv₀ (pow_pos hp n) (pow_pos hp (n - 1))).mpr
    (pow_le_pow_right₀ hH (Nat.sub_le n 1))
  simpa only [inv_pow] using h

theorem inverse_double_power_le_of_product_bound (H : ℝ) (hH : 0 < H) (n : ℕ)
    (a b c : ℝ) (hc : 0 ≤ c) (ha : H⁻¹ ^ n ≤ a) (hb : b ≤ H ^ n)
    (hProduct : a = b * c) : H⁻¹ ^ (2 * n) ≤ c := by
  have hUpper : H⁻¹ ^ n ≤ H ^ n * c := ha.trans (hProduct ▸ mul_le_mul_of_nonneg_right hb hc)
  have h := mul_le_mul_of_nonneg_left hUpper (pow_nonneg (inv_nonneg.mpr hH.le) n)
  have hRight : H⁻¹ ^ n * (H ^ n * c) = c := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hH.ne', one_pow, one_mul]
  rw [hRight] at h
  simpa only [← pow_add, ← two_mul] using h

theorem right_det_derivative_norm_lower {n r s : ℕ}
    (eigenvals μ : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hFactor : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly = ∏ j, (X - C (μ j)))
    (hSimple : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.Separable)
    (H : ℝ) (hH : 4 ≤ H) (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H)
    (hNorm : ∀ i, ‖μ i‖ ≤ 2) (hReference : ∀ i, ‖eigenvals i‖ ≤ 2)
    (i : Fin n) (hAway : ∀ j, μ i ≠ eigenvals j) :
    H⁻¹ ^ (2 * n) ≤ ‖rightDetDerivative eigenvals (μ i) Q F S‖ := by
  have hH1 : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval (μ i) = 0 := by
    rw [hFactor, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hDerivative := (inverse_power_weaken H hH1 n).trans
    (characteristic_derivative_norm_gap_bound _ μ hFactor hSimple H hH1 hGaps i)
  have hReferenceBound := (reference_characteristic_norm_bound eigenvals (μ i) (hNorm i) hReference).trans
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hH n)
  have hFactorDerivative := right_characteristic_derivative_factor eigenvals (μ i) Q F S hAway hRoot
  have hNormProduct := congrArg norm hFactorDerivative
  rw [norm_mul] at hNormProduct
  exact inverse_double_power_le_of_product_bound H hHpos n _ _ _ (norm_nonneg _)
    hDerivative hReferenceBound hNormProduct

theorem left_characteristic_derivative_factor {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i)
    (hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval z = 0) :
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.derivative.eval z =
      (Matrix.diagonal eigenvals).charpoly.eval z * leftDetDerivative eigenvals z Q F S := by
  have hSmall := (small_determinants_zero_at_eigenvalue eigenvals z Q F S hAway
    (by simpa only [characteristic_eval] using hRoot)).2
  apply polynomial_derivative_eq_factor_jacobi (fun w => leftSmall eigenvals w Q F S)
    (leftSmallDerivative eigenvals z Q F S)
    (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly (Matrix.diagonal eigenvals).charpoly z
    hSmall (hasDerivAt_leftSmall_entry eigenvals z Q F S hAway)
  filter_upwards [eventually_away_from_reference eigenvals z hAway] with w hw
  rw [characteristic_eval, characteristic_eval, ← small_determinants_equal eigenvals w Q F S]
  exact (characteristic_factorisation eigenvals w Q F S hw).symm

theorem right_left_det_derivatives_equal_at_root {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hAway : ∀ i, z ≠ eigenvals i)
    (hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval z = 0) :
    rightDetDerivative eigenvals z Q F S = leftDetDerivative eigenvals z Q F S := by
  have hDen : (Matrix.diagonal eigenvals).charpoly.eval z ≠ 0 := by
    rw [characteristic_eval]
    exact resolvent_denominator_det_ne_zero eigenvals z hAway
  exact mul_left_cancel₀ hDen ((right_characteristic_derivative_factor eigenvals z Q F S hAway hRoot).symm.trans
    (left_characteristic_derivative_factor eigenvals z Q F S hAway hRoot))

theorem left_det_derivative_norm_lower {n r s : ℕ}
    (eigenvals μ : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hFactor : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly = ∏ j, (X - C (μ j)))
    (hSimple : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.Separable)
    (H : ℝ) (hH : 4 ≤ H) (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H)
    (hNorm : ∀ i, ‖μ i‖ ≤ 2) (hReference : ∀ i, ‖eigenvals i‖ ≤ 2)
    (i : Fin n) (hAway : ∀ j, μ i ≠ eigenvals j) :
    H⁻¹ ^ (2 * n) ≤ ‖leftDetDerivative eigenvals (μ i) Q F S‖ := by
  have hRoot : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.eval (μ i) = 0 := by
    rw [hFactor, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [← right_left_det_derivatives_equal_at_root eigenvals (μ i) Q F S hAway hRoot]
  exact right_det_derivative_norm_lower eigenvals μ Q F S hFactor hSimple H hH hGaps hNorm hReference i hAway

theorem original_charpoly_eq_coordinates {n r s : ℕ}
    (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (eigenvals : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hWX : W₀ * X₀ = 1)
    (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀) :
    B.charpoly = (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly := by
  rw [hB, Matrix.charpoly_mul_comm]
  simp only [← Matrix.mul_assoc, hWX, Matrix.one_mul]

/-- Original-coordinate norm control supplies the current-root bounds even
when the reference-coordinate matrix has a very large operator norm. -/
theorem original_small_det_derivative_norm_lower {n r s : ℕ}
    (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (eigenvals μ : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (hWX : W₀ * X₀ = 1)
    (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hFactor : B.charpoly = ∏ j, (X - C (μ j))) (hSimple : B.charpoly.Separable)
    (hNormB : ‖B‖ ≤ 2) (H : ℝ) (hH : 4 ≤ H)
    (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H)
    (hReference : ∀ i, ‖eigenvals i‖ ≤ 2) (i : Fin n)
    (hAway : ∀ j, μ i ≠ eigenvals j) :
    H⁻¹ ^ (2 * n) ≤ ‖rightDetDerivative eigenvals (μ i) Q F S‖ ∧
      H⁻¹ ^ (2 * n) ≤ ‖leftDetDerivative eigenvals (μ i) Q F S‖ := by
  have hChar := original_charpoly_eq_coordinates B X₀ W₀ eigenvals Q F S hWX hB
  have hFactorA := hChar.symm.trans hFactor
  have hSimpleA : (Matrix.diagonal eigenvals + Q * F * Sᴴ).charpoly.Separable := hChar ▸ hSimple
  have hNorm (j : Fin n) : ‖μ j‖ ≤ 2 := by
    have hRoot : B.charpoly.IsRoot (μ j) := by
      change B.charpoly.eval (μ j) = 0
      rw [hFactor, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B (μ j) hRoot).trans hNormB
  exact ⟨right_det_derivative_norm_lower eigenvals μ Q F S hFactorA hSimpleA H hH hGaps hNorm hReference i hAway,
    left_det_derivative_norm_lower eigenvals μ Q F S hFactorA hSimpleA H hH hGaps hNorm hReference i hAway⟩

end NLAResolventDeterminantDerivative

end

/-! Actual source resolvent accuracy: ResolventCofactorLowerBounds. -/

noncomputable section

namespace NLAResolventCofactorLowerBounds

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAResolventCofactorCaps NLAResolventDeterminantDerivative NLAMatrixJacobi
open scoped BigOperators Matrix.Norms.L2Operator

theorem jacobi_norm_le_entry_bound {r : ℕ}
    (A D : Matrix (Fin r) (Fin r) ℂ) (M K : ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ i j, ‖A.adjugate i j‖ ≤ M)
    (hD : ‖D‖ ≤ K) :
    ‖∑ i, ∑ j, A.adjugate j i * D i j‖ ≤ (r : ℝ) ^ 2 * M * K := by
  calc
    ‖∑ i, ∑ j, A.adjugate j i * D i j‖ ≤
        ∑ i, ∑ j, ‖A.adjugate j i * D i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, M * K := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hA j i) ((entry_le_operatorNorm D i j).trans hD) (norm_nonneg _) hM
    _ = (r : ℝ) ^ 2 * M * K := by simp; ring

theorem cofactor_lower_of_jacobi_lower {n r : ℕ}
    (hn : 2 ≤ n) (hr : r ≤ n) (A D : Matrix (Fin r) (Fin r) ℂ)
    (H : ℝ) (hH : 1 ≤ H) (hNH : (n : ℝ) ≤ H)
    (hD : ‖D‖ ≤ H ^ 4)
    (hJac : H⁻¹ ^ (2 * n) ≤ ‖∑ i, ∑ j, A.adjugate j i * D i j‖) :
    ∃ a b, H⁻¹ ^ (5 * n) ≤ ‖A.adjugate a b‖ ∧
      ∀ i j, ‖A.adjugate i j‖ ≤ ‖A.adjugate a b‖ := by
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hAdj : A.adjugate ≠ 0 := by
    intro hz
    have hPositive : 0 < H⁻¹ ^ (2 * n) := pow_pos (inv_pos.mpr hHp) _
    simp only [hz, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero] at hJac
    linarith
  obtain ⟨a, b, _, hMax⟩ := exists_largest_nonzero_adjugate_entry A hAdj
  refine ⟨a, b, ?_, hMax⟩
  have hRH : (r : ℝ) ≤ H := (by exact_mod_cast hr : (r : ℝ) ≤ (n : ℝ)).trans hNH
  have hR2 : (r : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRH 2
  have hJUpper : ‖∑ i, ∑ j, A.adjugate j i * D i j‖ ≤
      H ^ 6 * ‖A.adjugate a b‖ := by
    calc
      _ ≤ (r : ℝ) ^ 2 * ‖A.adjugate a b‖ * H ^ 4 :=
        jacobi_norm_le_entry_bound A D _ _ (norm_nonneg _) (by positivity) hMax hD
      _ ≤ H ^ 2 * ‖A.adjugate a b‖ * H ^ 4 := by gcongr
      _ = H ^ 6 * ‖A.adjugate a b‖ := by ring
  have hLower : H⁻¹ ^ (2 * n + 6) ≤ ‖A.adjugate a b‖ := by
    have h := mul_le_mul_of_nonneg_left (hJac.trans hJUpper)
      (pow_nonneg (inv_nonneg.mpr hHp.le) 6)
    have hCancel : H⁻¹ ^ 6 * (H ^ 6 * ‖A.adjugate a b‖) = ‖A.adjugate a b‖ := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHp.ne', one_pow, one_mul]
    rw [hCancel] at h
    simpa only [← pow_add, Nat.add_comm] using h
  have hPow : H⁻¹ ^ (5 * n) ≤ H⁻¹ ^ (2 * n + 6) := by
    have h := (inv_le_inv₀ (pow_pos hHp (5 * n)) (pow_pos hHp (2 * n + 6))).mpr
      (pow_le_pow_right₀ hH (by omega : 2 * n + 6 ≤ 5 * n))
    simpa only [inv_pow] using h
  exact hPow.trans hLower

/-- Both true-root small adjugates contain an entry of source size H^(-5n).
The lower bound is derived from the original matrix and spectral gaps. -/
theorem actual_source_true_cofactor_lower {n r s : ℕ}
    (hn : 2 ≤ n) (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals μ : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hWX : W₀ * X₀ = 1) (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hFactor : B.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)))
    (hSimple : B.charpoly.Separable) (hNormB : ‖B‖ ≤ 2)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H)
    (hReferenceNorm : ∀ i, ‖eigenvals i‖ ≤ 2)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (i : Fin n) (hAway : ∀ j, μ i ≠ eigenvals j)
    (hReference : ∀ j, ‖μ i - eigenvals j‖⁻¹ ≤ H) :
    (∃ a b, H⁻¹ ^ (5 * n) ≤ ‖(rightSmall eigenvals (μ i) Q F S).adjugate a b‖ ∧
      ∀ k l, ‖(rightSmall eigenvals (μ i) Q F S).adjugate k l‖ ≤
        ‖(rightSmall eigenvals (μ i) Q F S).adjugate a b‖) ∧
    (∃ a b, H⁻¹ ^ (5 * n) ≤ ‖(leftSmall eigenvals (μ i) Q F S).adjugate a b‖ ∧
      ∀ k l, ‖(leftSmall eigenvals (μ i) Q F S).adjugate k l‖ ≤
        ‖(leftSmall eigenvals (μ i) Q F S).adjugate a b‖) := by
  have hLower := original_small_det_derivative_norm_lower B X₀ W₀ eigenvals μ Q F S hWX hB
    hFactor hSimple hNormB H (by linarith) hGaps hReferenceNorm i hAway
  have hCaps := NLASourceResolventCaps.actual_source_local_upper_caps eigenvals (μ i) (μ i)
    Q F S H hH hnH hr hs hAway hReference hQ hS hF (by simp; positivity)
  have hH1 : 1 ≤ H := by linarith
  have hN : (n : ℝ) ≤ H := (NLASourceResolventCaps.cast_le_fourth_power n).trans hnH
  exact ⟨cofactor_lower_of_jacobi_lower hn hr _ _ H hH1 hN hCaps.2.2.2.2.1 hLower.1,
    cofactor_lower_of_jacobi_lower hn hs _ _ H hH1 hN hCaps.2.2.2.2.2.1 hLower.2⟩

end NLAResolventCofactorLowerBounds

end

/-! Actual source resolvent accuracy: ResolventCofactorSelection. -/

noncomputable section

namespace NLAResolventCofactorSelection

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAAdjugateDifferentiation NLAResolventCofactorCaps NLASourceResolventCaps
open NLAMatrixJacobi
open scoped Matrix.Norms.L2Operator

theorem adjugate_entry_lipschitz_on_closed_disk {r : ℕ}
    (A D : ℂ → Matrix (Fin r) (Fin r) ℂ) (μ z : ℂ) (ρ M : ℝ)
    (hρ : 0 ≤ ρ) (hz : ‖z - μ‖ ≤ ρ)
    (hDeriv : ∀ w, ‖w - μ‖ ≤ ρ → ∀ i j, HasDerivAt (fun v => A v i j) (D w i j) w)
    (hCap : ∀ w, ‖w - μ‖ ≤ ρ → ‖adjugateDerivative (A w) (D w)‖ ≤ M)
    (i j : Fin r) : ‖(A z).adjugate i j - (A μ).adjugate i j‖ ≤ M * ‖z - μ‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => (A w).adjugate i j) (x := μ) (y := z) (C := M)
    (f' := fun w => adjugateDerivative (A w) (D w) i j)
    (s := Metric.closedBall μ ρ)
  · intro w hw
    have hw' : ‖w - μ‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    exact (hasDerivAt_adjugate_entry A (D w) w (hDeriv w hw') i j).hasDerivWithinAt
  · intro w hw
    have hw' : ‖w - μ‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    exact (entry_le_operatorNorm _ i j).trans (hCap w hw')
  · exact convex_closedBall μ ρ
  · exact Metric.mem_closedBall_self hρ
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using hz

theorem actual_source_adjugate_entry_error {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (μ z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hAway : ∀ i, μ ≠ eigenvals i) (hReference : ∀ i, ‖μ - eigenvals i‖⁻¹ ≤ H)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) :
    (∀ i j, ‖(rightSmall eigenvals z Q F S).adjugate i j -
      (rightSmall eigenvals μ Q F S).adjugate i j‖ ≤ H ^ (6 * n) * ‖z - μ‖) ∧
    (∀ i j, ‖(leftSmall eigenvals z Q F S).adjugate i j -
      (leftSmall eigenvals μ Q F S).adjugate i j‖ ≤ H ^ (6 * n) * ‖z - μ‖) := by
  have hCaps (w : ℂ) (hw : ‖w - μ‖ ≤ (2 * H)⁻¹) :=
    actual_source_local_upper_caps eigenvals μ w Q F S H hH hnH hr hs hAway hReference hQ hS hF hw
  constructor
  · intro i j
    apply adjugate_entry_lipschitz_on_closed_disk (fun w => rightSmall eigenvals w Q F S)
      (fun w => rightSmallDerivative eigenvals w Q F S) μ z _ _ (by positivity) hz
      (fun w hw => hasDerivAt_rightSmall_entry eigenvals w Q F S (hCaps w hw).1)
      (fun w hw => (hCaps w hw).2.2.2.2.2.2.2.2.1) i j
  · intro i j
    apply adjugate_entry_lipschitz_on_closed_disk (fun w => leftSmall eigenvals w Q F S)
      (fun w => leftSmallDerivative eigenvals w Q F S) μ z _ _ (by positivity) hz
      (fun w hw => hasDerivAt_leftSmall_entry eigenvals w Q F S (hCaps w hw).1)
      (fun w hw => (hCaps w hw).2.2.2.2.2.2.2.2.2) i j

theorem source_root_accuracy_mem_disk {n : ℕ} (hn : 1 ≤ n) (H : ℝ) (hH : 100 ≤ H) :
    H⁻¹ ^ (60 * n) ≤ (2 * H)⁻¹ := by
  have hHp : 0 < H := by linarith
  have hInv0 : 0 ≤ H⁻¹ := inv_nonneg.mpr hHp.le
  have hInv1 : H⁻¹ ≤ 1 := (inv_le_one₀ hHp).mpr (by linarith)
  have hInv2 : H⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hHp (by norm_num)).mpr (by linarith)
  calc
    _ ≤ H⁻¹ ^ 2 := pow_le_pow_of_le_one hInv0 hInv1 (by omega)
    _ ≤ H⁻¹ * (2 : ℝ)⁻¹ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hInv2 hInv0
    _ = (2 * H)⁻¹ := by rw [_root_.mul_inv_rev]

theorem source_adjugate_accuracy_product (n : ℕ) (H : ℝ) (hH : 0 < H) :
    H ^ (6 * n) * H⁻¹ ^ (60 * n) = H⁻¹ ^ (54 * n) := by
  have hExponent : 60 * n = 6 * n + 54 * n := by omega
  rw [hExponent, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hH.ne', one_pow, one_mul]

theorem source_adjugate_error_margin {n : ℕ} (hn : 1 ≤ n) (H : ℝ) (hH : 100 ≤ H) :
    4 * H⁻¹ ^ (54 * n) ≤ H⁻¹ ^ (5 * n) := by
  have hHp : 0 < H := by linarith
  have hInv0 : 0 ≤ H⁻¹ := inv_nonneg.mpr hHp.le
  have hInv1 : H⁻¹ ≤ 1 := (inv_le_one₀ hHp).mpr (by linarith)
  have hInv4 : H⁻¹ ≤ (4 : ℝ)⁻¹ := (inv_le_inv₀ hHp (by norm_num)).mpr (by linarith)
  have hTail : H⁻¹ ^ (49 * n) ≤ (4 : ℝ)⁻¹ := by
    calc
      _ ≤ H⁻¹ ^ 1 := pow_le_pow_of_le_one hInv0 hInv1 (by omega)
      _ ≤ (4 : ℝ)⁻¹ := by simpa only [pow_one] using hInv4
  have hFactor : 4 * H⁻¹ ^ (49 * n) ≤ 1 := by linarith
  calc
    _ = H⁻¹ ^ (5 * n) * (4 * H⁻¹ ^ (49 * n)) := by
      have hExponent : 54 * n = 5 * n + 49 * n := by omega
      rw [hExponent, pow_add]
      ring
    _ ≤ H⁻¹ ^ (5 * n) * 1 := mul_le_mul_of_nonneg_left hFactor (pow_nonneg hInv0 _)
    _ = _ := mul_one _

/-- The actual source accuracy retains at least half the true cofactor lower
bound for every maximum-entry choice, including all tied maxima. -/
theorem selected_entry_at_source_accuracy {n r : ℕ} (hn : 1 ≤ n)
    (T A : Matrix (Fin r) (Fin r) ℂ) (i j a b : Fin r) (H : ℝ) (hH : 100 ≤ H)
    (hLower : H⁻¹ ^ (5 * n) ≤ ‖T a b‖)
    (hError : ∀ k l, ‖A k l - T k l‖ ≤ H⁻¹ ^ (54 * n))
    (hMax : ∀ k l, ‖A k l‖ ≤ ‖A i j‖) :
    H⁻¹ ^ (5 * n) / 2 ≤ ‖T i j‖ := by
  have hRetain := selected_entry_retains_lower_bound T A i j a b _ _ hLower hError hMax
  have hMargin := source_adjugate_error_margin hn H hH
  linarith

theorem actual_source_accurate_adjugate_error {n r s : ℕ} (hn : 1 ≤ n)
    (eigenvals : Fin n → ℂ) (μ z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hAway : ∀ i, μ ≠ eigenvals i) (hReference : ∀ i, ‖μ - eigenvals i‖⁻¹ ≤ H)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hz : ‖z - μ‖ ≤ H⁻¹ ^ (60 * n)) :
    (∀ i j, ‖(rightSmall eigenvals z Q F S).adjugate i j -
      (rightSmall eigenvals μ Q F S).adjugate i j‖ ≤ H⁻¹ ^ (54 * n)) ∧
    (∀ i j, ‖(leftSmall eigenvals z Q F S).adjugate i j -
      (leftSmall eigenvals μ Q F S).adjugate i j‖ ≤ H⁻¹ ^ (54 * n)) := by
  have hError := actual_source_adjugate_entry_error eigenvals μ z Q F S H hH hnH hr hs
    hAway hReference hQ hS hF (hz.trans (source_root_accuracy_mem_disk hn H hH))
  have hProduct := source_adjugate_accuracy_product n H (by linarith)
  constructor
  · intro i j
    exact (hError.1 i j).trans (hProduct ▸ mul_le_mul_of_nonneg_left hz (by positivity))
  · intro i j
    exact (hError.2 i j).trans (hProduct ▸ mul_le_mul_of_nonneg_left hz (by positivity))

/-- This is the closed source-hypothesis selection result: the indices are
chosen at the query, and both retained true-root entries are quantitatively
nonzero. No continuity/error/cofactor witness is supplied by the caller. -/
theorem actual_source_selected_cofactor_lower {n r s : ℕ}
    (hn : 2 ≤ n) (B X₀ W₀ : Matrix (Fin n) (Fin n) ℂ)
    (eigenvals μ : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (hWX : W₀ * X₀ = 1) (hB : B = X₀ * (Matrix.diagonal eigenvals + Q * F * Sᴴ) * W₀)
    (hFactor : B.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)))
    (hSimple : B.charpoly.Separable) (hNormB : ‖B‖ ≤ 2)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hGaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H)
    (hReferenceNorm : ∀ i, ‖eigenvals i‖ ≤ 2)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (i : Fin n) (hAway : ∀ j, μ i ≠ eigenvals j)
    (hReference : ∀ j, ‖μ i - eigenvals j‖⁻¹ ≤ H)
    (z : ℂ) (hz : ‖z - μ i‖ ≤ H⁻¹ ^ (60 * n))
    (a b : Fin r) (c d : Fin s)
    (hRightMax : ∀ k l, ‖(rightSmall eigenvals z Q F S).adjugate k l‖ ≤
      ‖(rightSmall eigenvals z Q F S).adjugate a b‖)
    (hLeftMax : ∀ k l, ‖(leftSmall eigenvals z Q F S).adjugate k l‖ ≤
      ‖(leftSmall eigenvals z Q F S).adjugate c d‖) :
    H⁻¹ ^ (5 * n) / 2 ≤ ‖(rightSmall eigenvals (μ i) Q F S).adjugate a b‖ ∧
      H⁻¹ ^ (5 * n) / 2 ≤ ‖(leftSmall eigenvals (μ i) Q F S).adjugate c d‖ := by
  have hTrue := NLAResolventCofactorLowerBounds.actual_source_true_cofactor_lower hn B X₀ W₀
    eigenvals μ Q F S hWX hB hFactor hSimple hNormB H hH hnH hr hs hGaps hReferenceNorm
    hQ hS hF i hAway hReference
  obtain ⟨a₀, b₀, hRight, _⟩ := hTrue.1
  obtain ⟨c₀, d₀, hLeft, _⟩ := hTrue.2
  have hn1 : 1 ≤ n := by omega
  have hError := actual_source_accurate_adjugate_error hn1 eigenvals (μ i) z Q F S
    H hH hnH hr hs hAway hReference hQ hS hF hz
  exact ⟨selected_entry_at_source_accuracy hn1 _ _ a b a₀ b₀ H hH hRight hError.1 hRightMax,
    selected_entry_at_source_accuracy hn1 _ _ c d c₀ d₀ H hH hLeft hError.2 hLeftMax⟩

end NLAResolventCofactorSelection

end

/-! Actual source resolvent accuracy: ResolventVectorNormLower. -/

noncomputable section

namespace NLAResolventVectorNormLower

open Matrix WithLp NLAResolventVectorAlgebra NLAResolventCofactorSelection
open scoped BigOperators Matrix.Norms.L2Operator

theorem rectangular_entry_le_operatorNorm {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) (j : Fin s) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin s) := toLp 2 (Pi.single j (1 : ℂ))
  calc
    ‖A i j‖ = ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r)) i‖ := by
      simp [Matrix.mulVec_single_one, Matrix.col_apply]
    _ ≤ ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r))‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v
    _ = ‖A‖ := by simp [v]

theorem gram_left_inverse {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (γ : Fin r → ℝ) (hGram : Qᴴ * Q = Matrix.diagonal (fun i => (γ i : ℂ)))
    (hγ : ∀ i, (1 / 4 : ℝ) ≤ γ i) :
    (Matrix.diagonal (fun i => (γ i : ℂ)⁻¹) * Qᴴ) * Q = 1 := by
  rw [Matrix.mul_assoc, hGram, Matrix.diagonal_mul_diagonal]
  have hγnz (i : Fin r) : (γ i : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hγ i)))
  simp only [inv_mul_cancel₀ (hγnz _), Matrix.diagonal_one]

theorem gram_left_inverse_norm_le {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (γ : Fin r → ℝ) (hγ : ∀ i, (1 / 4 : ℝ) ≤ γ i) (hQ : ‖Q‖ ≤ 1) :
    ‖Matrix.diagonal (fun i => (γ i : ℂ)⁻¹) * Qᴴ‖ ≤ 4 := by
  have hDiag : ‖Matrix.diagonal (fun i => (γ i : ℂ)⁻¹)‖ ≤ 4 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    intro i
    have hγp : 0 < γ i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hγ i)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγp]
    have hInv := (inv_le_inv₀ hγp (by norm_num : (0 : ℝ) < 1 / 4)).mpr (hγ i)
    norm_num at hInv
    exact hInv
  calc
    _ ≤ ‖Matrix.diagonal (fun i => (γ i : ℂ)⁻¹)‖ * ‖Qᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 4 * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = 4 := by ring

theorem reference_denominator_norm_le_four {n : ℕ} (eigenvals : Fin n → ℂ) (μ : ℂ)
    (hμ : ‖μ‖ ≤ 2) (hReference : ∀ i, ‖eigenvals i‖ ≤ 2) :
    ‖μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals‖ ≤ 4 := by
  have hEq : μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals =
      Matrix.diagonal (fun i => μ - eigenvals i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hEq, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    (fun i => (norm_sub_le _ _).trans (by linarith [hReference i]))

theorem right_vector_recovers_column {n r : ℕ}
    (eigenvals : Fin n → ℂ) (μ : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (c : Matrix (Fin r) (Fin 1) ℂ) (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ)
    (L : Matrix (Fin r) (Fin n) ℂ) (hL : L * Q = 1) (hWX : W₀ * X₀ = 1)
    (hAway : ∀ i, μ ≠ eigenvals i) :
    L * ((μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals) *
      (W₀ * (X₀ * (NLAResolventVectorAlgebra.resolvent eigenvals μ * Q * c)))) = c := by
  simp only [← Matrix.mul_assoc, hWX, Matrix.mul_one,
    resolvent_right_inverse eigenvals μ hAway, hL, Matrix.one_mul]

theorem true_right_vector_lower_from_entry {n r : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (μ : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (c : Matrix (Fin r) (Fin 1) ℂ) (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ)
    (γ : Fin r → ℝ) (hGram : Qᴴ * Q = Matrix.diagonal (fun i => (γ i : ℂ)))
    (hγ : ∀ i, (1 / 4 : ℝ) ≤ γ i) (hQ : ‖Q‖ ≤ 1) (hWX : W₀ * X₀ = 1)
    (H : ℝ) (hH : 100 ≤ H) (hW : ‖W₀‖ ≤ H) (hμ : ‖μ‖ ≤ 2)
    (hReference : ∀ i, ‖eigenvals i‖ ≤ 2) (hAway : ∀ i, μ ≠ eigenvals i)
    (a : Fin r) (hEntry : H⁻¹ ^ (5 * n) / 2 ≤ ‖c a 0‖) :
    H⁻¹ ^ (8 * n) ≤ ‖X₀ * (NLAResolventVectorAlgebra.resolvent eigenvals μ * Q * c)‖ := by
  let L := Matrix.diagonal (fun i => (γ i : ℂ)⁻¹) * Qᴴ
  let D := μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal eigenvals
  let x := X₀ * (NLAResolventVectorAlgebra.resolvent eigenvals μ * Q * c)
  have hL : L * Q = 1 := gram_left_inverse Q γ hGram hγ
  have hLN : ‖L‖ ≤ 4 := gram_left_inverse_norm_le Q γ hγ hQ
  have hDN : ‖D‖ ≤ 4 := reference_denominator_norm_le_four eigenvals μ hμ hReference
  have hRecovery : L * (D * (W₀ * x)) = c := right_vector_recovers_column eigenvals μ Q c X₀ W₀ L hL hWX hAway
  have hcUpper : ‖c‖ ≤ 16 * H * ‖x‖ := by
    rw [← hRecovery]
    calc
      _ ≤ ‖L‖ * (‖D‖ * (‖W₀‖ * ‖x‖)) :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 4 * (4 * (H * ‖x‖)) := by gcongr
      _ = _ := by ring
  have hEntryUpper := (rectangular_entry_le_operatorNorm c a 0).trans hcUpper
  have hHp : 0 < H := by linarith
  have hInv0 : 0 ≤ H⁻¹ := inv_nonneg.mpr hHp.le
  have hInv1 : H⁻¹ ≤ 1 := (inv_le_one₀ hHp).mpr (by linarith)
  have hInv32 : H⁻¹ ≤ (32 : ℝ)⁻¹ := (inv_le_inv₀ hHp (by norm_num)).mpr (by linarith)
  have hTail : H⁻¹ ^ (3 * n - 1) ≤ (32 : ℝ)⁻¹ := by
    calc
      _ ≤ H⁻¹ ^ 1 := pow_le_pow_of_le_one hInv0 hInv1 (by omega)
      _ ≤ (32 : ℝ)⁻¹ := by simpa only [pow_one] using hInv32
  have hNumeric : 32 * H * H⁻¹ ^ (8 * n) ≤ H⁻¹ ^ (5 * n) := by
    have hExponent : 8 * n = 1 + (5 * n + (3 * n - 1)) := by omega
    rw [hExponent, pow_add, pow_one, ← mul_assoc, mul_assoc (32 : ℝ) H, mul_inv_cancel₀ hHp.ne', mul_one,
      pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hTail (pow_nonneg hInv0 (5 * n))]
  change H⁻¹ ^ (8 * n) ≤ ‖x‖
  nlinarith

theorem conjugate_resolvent {n : ℕ} (eigenvals : Fin n → ℂ) (μ : ℂ) :
    NLAResolventVectorAlgebra.resolvent (fun i => star (eigenvals i)) (star μ) =
      (NLAResolventVectorAlgebra.resolvent eigenvals μ)ᴴ := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [NLAResolventVectorAlgebra.resolvent]
  · simp [NLAResolventVectorAlgebra.resolvent, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem true_left_vector_lower_from_entry {n s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (μ : ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (d : Matrix (Fin 1) (Fin s) ℂ) (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ)
    (γ : Fin s → ℝ) (hGram : Sᴴ * S = Matrix.diagonal (fun i => (γ i : ℂ)))
    (hγ : ∀ i, (1 / 4 : ℝ) ≤ γ i) (hS : ‖S‖ ≤ 1) (hWX : W₀ * X₀ = 1)
    (H : ℝ) (hH : 100 ≤ H) (hX : ‖X₀‖ ≤ H) (hμ : ‖μ‖ ≤ 2)
    (hReference : ∀ i, ‖eigenvals i‖ ≤ 2) (hAway : ∀ i, μ ≠ eigenvals i)
    (a : Fin s) (hEntry : H⁻¹ ^ (5 * n) / 2 ≤ ‖d 0 a‖) :
    H⁻¹ ^ (8 * n) ≤ ‖(d * Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals μ) * W₀‖ := by
  have hAdjWX : X₀ᴴ * W₀ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hWX]; simp
  have hW : ‖X₀ᴴ‖ ≤ H := by simpa only [Matrix.l2_opNorm_conjTranspose] using hX
  have hμ' : ‖star μ‖ ≤ 2 := by simpa only [norm_star] using hμ
  have hRef (i : Fin n) : ‖star (eigenvals i)‖ ≤ 2 := by simpa only [norm_star] using hReference i
  have hAway' (i : Fin n) : star μ ≠ star (eigenvals i) := fun h => hAway i (star_injective h)
  have hEntry' : H⁻¹ ^ (5 * n) / 2 ≤ ‖dᴴ a 0‖ := by simpa only [Matrix.conjTranspose_apply, norm_star] using hEntry
  have h := true_right_vector_lower_from_entry hn (fun i => star (eigenvals i)) (star μ)
    S dᴴ W₀ᴴ X₀ᴴ γ hGram hγ hS hAdjWX H hH hW hμ' hRef hAway' a hEntry'
  rw [conjugate_resolvent] at h
  have hEq : W₀ᴴ * ((NLAResolventVectorAlgebra.resolvent eigenvals μ)ᴴ * S * dᴴ) =
      ((d * Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals μ) * W₀)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hEq, Matrix.l2_opNorm_conjTranspose] at h
  exact h

end NLAResolventVectorNormLower

end

/-! Actual source resolvent accuracy: MatrixVectorNormBridge. -/

noncomputable section

namespace NLAMatrixVectorNormBridge

open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

def columnMatrix {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (j : Fin s) :
    Matrix (Fin r) (Fin 1) ℂ := fun i _ => A i j

def rowMatrix {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) :
    Matrix (Fin 1) (Fin s) ℂ := fun _ j => A i j

theorem singleton_matrix_norm (A : Matrix (Fin 1) (Fin 1) ℂ) : ‖A‖ = ‖A 0 0‖ := by
  have hA : A = Matrix.diagonal (fun _ : Fin 1 => A 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hA, Matrix.l2_opNorm_diagonal]
  simp

theorem column_operator_norm_eq_euclidean {n : ℕ} (c : Matrix (Fin n) (Fin 1) ℂ) :
    ‖c‖ = ‖(toLp 2 (fun i => c i 0) : EuclideanSpace ℂ (Fin n))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖c‖ ^ 2 = ‖cᴴ * c‖ := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
    _ = ‖(cᴴ * c) 0 0‖ := singleton_matrix_norm _
    _ = ‖((∑ i, ‖c i 0‖ ^ 2 : ℝ) : ℂ)‖ := by
      congr 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      have hScalar : star (c i 0) * c i 0 = (Complex.normSq (c i 0) : ℂ) := by
        apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
      simpa only [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using hScalar
    _ = ∑ i, ‖c i 0‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ = _ := by simpa only [WithLp.ofLp_toLp] using
      (EuclideanSpace.norm_sq_eq (toLp 2 (fun i => c i 0) : EuclideanSpace ℂ (Fin n))).symm

theorem row_operator_norm_eq_euclidean {n : ℕ} (d : Matrix (Fin 1) (Fin n) ℂ) :
    ‖d‖ = ‖(toLp 2 (fun i => d 0 i) : EuclideanSpace ℂ (Fin n))‖ := by
  have h := column_operator_norm_eq_euclidean dᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at h
  rw [h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Matrix.conjTranspose_apply, norm_star]

theorem matrix_column_norm_le {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (j : Fin s) :
    ‖columnMatrix A j‖ ≤ ‖A‖ := by
  rw [column_operator_norm_eq_euclidean]
  have h := Matrix.l2_opNorm_mulVec A
    (toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin s))
  have hBasis : ‖(toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin s))‖ = 1 := by simp
  rw [hBasis, mul_one] at h
  simp only [Matrix.mulVec_single_one] at h
  convert! h using 1

theorem matrix_row_norm_le {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) :
    ‖rowMatrix A i‖ ≤ ‖A‖ := by
  have h := matrix_column_norm_le Aᴴ i
  rw [Matrix.l2_opNorm_conjTranspose] at h
  have hEq : columnMatrix Aᴴ i = (rowMatrix A i)ᴴ := by rfl
  rw [hEq, Matrix.l2_opNorm_conjTranspose] at h
  exact h

theorem adjugateColumn_norm_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) :
    ‖NLAResolventVectorAlgebra.adjugateColumn A j‖ ≤ ‖A.adjugate‖ := by
  rw [column_operator_norm_eq_euclidean]
  have h := Matrix.l2_opNorm_mulVec A.adjugate
    (toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r))
  have hBasis : ‖(toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r))‖ = 1 := by simp
  rw [hBasis, mul_one] at h
  simp only [Matrix.mulVec_single_one] at h
  convert! h using 1

theorem adjugateRow_norm_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    ‖NLAResolventVectorAlgebra.adjugateRow A i‖ ≤ ‖A.adjugate‖ := by
  rw [row_operator_norm_eq_euclidean]
  have h := Matrix.l2_opNorm_mulVec (A.adjugate)ᴴ
    (toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ (Fin r))
  rw [Matrix.l2_opNorm_conjTranspose] at h
  have hConjNorm : ‖(toLp 2 (fun j => star (A.adjugate i j)) : EuclideanSpace ℂ (Fin r))‖ =
      ‖(toLp 2 (fun j => A.adjugate i j) : EuclideanSpace ℂ (Fin r))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, norm_star]
  have hBasis : ‖(toLp 2 (Pi.single i (1 : ℂ)) : EuclideanSpace ℂ (Fin r))‖ = 1 := by simp
  rw [hBasis, mul_one] at h
  simp only [Matrix.mulVec_single_one] at h
  have h' : ‖(toLp 2 (fun j => star (A.adjugate i j)) : EuclideanSpace ℂ (Fin r))‖ ≤ ‖A.adjugate‖ := by
    convert! h using 1
  rw [hConjNorm] at h'
  exact h'

end NLAMatrixVectorNormBridge

end

/-! Actual source resolvent accuracy: ResolventVectorDerivatives. -/

noncomputable section

namespace NLAResolventVectorDerivatives

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAAdjugateDifferentiation NLAMatrixVectorNormBridge
open scoped BigOperators Matrix.Norms.L2Operator

theorem matrix_hasDerivAt_of_entries {r s : ℕ}
    (A : ℂ → Matrix (Fin r) (Fin s) ℂ) (D : Matrix (Fin r) (Fin s) ℂ) (z : ℂ)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (D i j) z) : HasDerivAt A D z := by
  convert! (hasFDerivAt_pi.mpr (fun i =>
    hasFDerivAt_pi.mpr (fun j => (hA i j).hasFDerivAt))).hasDerivAt using 1
  ext i j
  simp

theorem matrix_mul_entry_hasDerivAt {r s t : ℕ}
    (A : ℂ → Matrix (Fin r) (Fin s) ℂ) (B : ℂ → Matrix (Fin s) (Fin t) ℂ)
    (D : Matrix (Fin r) (Fin s) ℂ) (E : Matrix (Fin s) (Fin t) ℂ) (z : ℂ)
    (hA : ∀ i j, HasDerivAt (fun w => A w i j) (D i j) z)
    (hB : ∀ i j, HasDerivAt (fun w => B w i j) (E i j) z) (i : Fin r) (j : Fin t) :
    HasDerivAt (fun w => (A w * B w) i j) ((D * B z + A z * E) i j) z := by
  convert! HasDerivAt.fun_sum
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) => (hA i k).mul (hB k j)) using 1 <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply]

def resolventDerivative {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  -(NLAResolventVectorAlgebra.resolvent eigenvals z * NLAResolventVectorAlgebra.resolvent eigenvals z)

theorem resolvent_entry_hasDerivAt {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ i, z ≠ eigenvals i) (i j : Fin n) :
    HasDerivAt (fun w => NLAResolventVectorAlgebra.resolvent eigenvals w i j)
      (resolventDerivative eigenvals z i j) z := by
  by_cases hij : i = j
  · subst j
    have h := ((hasDerivAt_id z).sub_const (eigenvals i)).inv (sub_ne_zero.mpr (hAway i))
    convert! h using 1 <;>
      simp [NLAResolventVectorAlgebra.resolvent, resolventDerivative, div_eq_mul_inv, pow_two]
    rfl
  · convert! hasDerivAt_const z (0 : ℂ) using 1 <;>
      simp [NLAResolventVectorAlgebra.resolvent, resolventDerivative, hij]

def rightVector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) :
    Matrix (Fin n) (Fin 1) ℂ :=
  X₀ * (NLAResolventVectorAlgebra.resolvent eigenvals z * Q * adjugateColumn (rightSmall eigenvals z Q F S) j)

def leftVector {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s) :
    Matrix (Fin 1) (Fin n) ℂ :=
  (adjugateRow (leftSmall eigenvals z Q F S) i * Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals z) * W₀

def rightVectorDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) :
    Matrix (Fin n) (Fin 1) ℂ :=
  X₀ * (resolventDerivative eigenvals z * Q * adjugateColumn (rightSmall eigenvals z Q F S) j +
    NLAResolventVectorAlgebra.resolvent eigenvals z * Q *
      columnMatrix (adjugateDerivative (rightSmall eigenvals z Q F S)
        (rightSmallDerivative eigenvals z Q F S)) j)

def leftVectorDerivative {n r s : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (F : Matrix (Fin r) (Fin s) ℂ)
    (S : Matrix (Fin n) (Fin s) ℂ) (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s) :
    Matrix (Fin 1) (Fin n) ℂ :=
  (rowMatrix (adjugateDerivative (leftSmall eigenvals z Q F S)
      (leftSmallDerivative eigenvals z Q F S)) i * Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals z +
    adjugateRow (leftSmall eigenvals z Q F S) i * Sᴴ * resolventDerivative eigenvals z) * W₀

theorem rightVector_entry_hasDerivAt {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) (hAway : ∀ i, z ≠ eigenvals i)
    (a : Fin n) (b : Fin 1) :
    HasDerivAt (fun w => rightVector eigenvals w Q F S X₀ j a b)
      (rightVectorDerivative eigenvals z Q F S X₀ j a b) z := by
  have hRQ := matrix_mul_entry_hasDerivAt (fun w => NLAResolventVectorAlgebra.resolvent eigenvals w)
    (fun _ => Q) (resolventDerivative eigenvals z) 0 z
    (resolvent_entry_hasDerivAt eigenvals z hAway) (fun i j => hasDerivAt_const z (Q i j))
  simp only [Matrix.mul_zero, add_zero] at hRQ
  have hC (a : Fin r) (b : Fin 1) := hasDerivAt_adjugate_entry
    (fun w => rightSmall eigenvals w Q F S) (rightSmallDerivative eigenvals z Q F S) z
    (hasDerivAt_rightSmall_entry eigenvals z Q F S hAway) a j
  have hRQC := matrix_mul_entry_hasDerivAt
    (fun w => NLAResolventVectorAlgebra.resolvent eigenvals w * Q)
    (fun w => adjugateColumn (rightSmall eigenvals w Q F S) j)
    (resolventDerivative eigenvals z * Q)
    (fun a (_ : Fin 1) => adjugateDerivative (rightSmall eigenvals z Q F S)
      (rightSmallDerivative eigenvals z Q F S) a j) z hRQ hC
  have hX := matrix_mul_entry_hasDerivAt (fun _ => X₀)
    (fun w => NLAResolventVectorAlgebra.resolvent eigenvals w * Q * adjugateColumn (rightSmall eigenvals w Q F S) j)
    0 _ z (fun i j => hasDerivAt_const z (X₀ i j)) hRQC a b
  convert! hX using 1 <;>
    simp only [rightVector, rightVectorDerivative, Matrix.zero_mul, zero_add, columnMatrix]
  rfl

theorem leftVector_entry_hasDerivAt {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s) (hAway : ∀ i, z ≠ eigenvals i)
    (a : Fin 1) (b : Fin n) :
    HasDerivAt (fun w => leftVector eigenvals w Q F S W₀ i a b)
      (leftVectorDerivative eigenvals z Q F S W₀ i a b) z := by
  have hD (a : Fin 1) (b : Fin s) := hasDerivAt_adjugate_entry
    (fun w => leftSmall eigenvals w Q F S) (leftSmallDerivative eigenvals z Q F S) z
    (hasDerivAt_leftSmall_entry eigenvals z Q F S hAway) i b
  have hDS := matrix_mul_entry_hasDerivAt
    (fun w => adjugateRow (leftSmall eigenvals w Q F S) i) (fun _ => Sᴴ)
    (fun (_ : Fin 1) b => adjugateDerivative (leftSmall eigenvals z Q F S)
      (leftSmallDerivative eigenvals z Q F S) i b) 0 z hD
    (fun i j => hasDerivAt_const z (Sᴴ i j))
  simp only [Matrix.mul_zero, add_zero] at hDS
  have hDSR := matrix_mul_entry_hasDerivAt
    (fun w => adjugateRow (leftSmall eigenvals w Q F S) i * Sᴴ)
    (fun w => NLAResolventVectorAlgebra.resolvent eigenvals w) _ _ z hDS
    (resolvent_entry_hasDerivAt eigenvals z hAway)
  have hW := matrix_mul_entry_hasDerivAt
    (fun w => adjugateRow (leftSmall eigenvals w Q F S) i * Sᴴ * NLAResolventVectorAlgebra.resolvent eigenvals w)
    (fun _ => W₀) _ 0 z hDSR (fun i j => hasDerivAt_const z (W₀ i j)) a b
  convert! hW using 1 <;>
    simp only [leftVector, leftVectorDerivative, Matrix.mul_zero, add_zero, rowMatrix]
  rfl

theorem rightVector_hasDerivAt {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) (hAway : ∀ i, z ≠ eigenvals i) :
    HasDerivAt (fun w => rightVector eigenvals w Q F S X₀ j)
      (rightVectorDerivative eigenvals z Q F S X₀ j) z :=
  matrix_hasDerivAt_of_entries _ _ _ (rightVector_entry_hasDerivAt eigenvals z Q F S X₀ j hAway)

theorem leftVector_hasDerivAt {n r s : ℕ}
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s) (hAway : ∀ i, z ≠ eigenvals i) :
    HasDerivAt (fun w => leftVector eigenvals w Q F S W₀ i)
      (leftVectorDerivative eigenvals z Q F S W₀ i) z :=
  matrix_hasDerivAt_of_entries _ _ _ (leftVector_entry_hasDerivAt eigenvals z Q F S W₀ i hAway)

end NLAResolventVectorDerivatives

end

/-! Actual source resolvent accuracy: ResolventVectorUpperCaps. -/

noncomputable section

namespace NLAResolventVectorUpperCaps

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAAdjugateDifferentiation NLAMatrixVectorNormBridge NLAResolventVectorDerivatives
open scoped Matrix.Norms.L2Operator

theorem vector_value_numeric_cap {n : ℕ} (hn : 2 ≤ n) (H : ℝ) (hH : 100 ≤ H) :
    2 * H ^ (4 * n + 2) ≤ H ^ (6 * n) := by
  have hH1 : 1 ≤ H := by linarith
  calc
    _ ≤ H * H ^ (4 * n + 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = H ^ (4 * n + 3) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)

theorem vector_derivative_numeric_cap {n : ℕ} (hn : 2 ≤ n) (H : ℝ) (hH : 100 ≤ H) :
    4 * H ^ (4 * n + 3) + 2 * H ^ (6 * n + 2) ≤ H ^ (8 * n) := by
  have hH1 : 1 ≤ H := by linarith
  have hPow : H ^ (4 * n + 3) ≤ H ^ (6 * n + 2) := pow_le_pow_right₀ hH1 (by omega)
  calc
    _ ≤ 6 * H ^ (6 * n + 2) := by linarith
    _ ≤ H * H ^ (6 * n + 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = H ^ (6 * n + 3) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)

theorem resolventDerivative_norm_cap {n : ℕ} (eigenvals : Fin n → ℂ) (z : ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H) :
    ‖resolventDerivative eigenvals z‖ ≤ 4 * H ^ 2 := by
  unfold resolventDerivative
  rw [norm_neg]
  have hSquare := pow_le_pow_left₀
    (norm_nonneg (NLAResolventVectorAlgebra.resolvent eigenvals z)) hR 2
  exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [hSquare])

theorem rightVector_norm_cap {n r s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r)
    (H : ℝ) (hH : 100 ≤ H) (hX : ‖X₀‖ ≤ H) (hQ : ‖Q‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H)
    (hAdj : ‖(rightSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n)) :
    ‖rightVector eigenvals z Q F S X₀ j‖ ≤ H ^ (6 * n) := by
  have hC := (adjugateColumn_norm_le (rightSmall eigenvals z Q F S) j).trans hAdj
  unfold rightVector
  calc
    _ ≤ ‖X₀‖ * ((‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ * ‖Q‖) *
        ‖adjugateColumn (rightSmall eigenvals z Q F S) j‖) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ H * (((2 * H) * 1) * H ^ (4 * n)) := by gcongr
    _ = 2 * H ^ (4 * n + 2) := by rw [pow_add]; ring
    _ ≤ _ := vector_value_numeric_cap hn H hH

theorem leftVector_norm_cap {n r s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s)
    (H : ℝ) (hH : 100 ≤ H) (hW : ‖W₀‖ ≤ H) (hS : ‖S‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H)
    (hAdj : ‖(leftSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n)) :
    ‖leftVector eigenvals z Q F S W₀ i‖ ≤ H ^ (6 * n) := by
  have hD := (adjugateRow_norm_le (leftSmall eigenvals z Q F S) i).trans hAdj
  unfold leftVector
  calc
    _ ≤ ((‖adjugateRow (leftSmall eigenvals z Q F S) i‖ * ‖Sᴴ‖) *
        ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖) * ‖W₀‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ ((H ^ (4 * n) * 1) * (2 * H)) * H := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = 2 * H ^ (4 * n + 2) := by rw [pow_add]; ring
    _ ≤ _ := vector_value_numeric_cap hn H hH

theorem rightVectorDerivative_norm_cap {n r s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r)
    (H : ℝ) (hH : 100 ≤ H) (hX : ‖X₀‖ ≤ H) (hQ : ‖Q‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H)
    (hAdj : ‖(rightSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n))
    (hAdj' : ‖adjugateDerivative (rightSmall eigenvals z Q F S)
      (rightSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n)) :
    ‖rightVectorDerivative eigenvals z Q F S X₀ j‖ ≤ H ^ (8 * n) := by
  have hC := (adjugateColumn_norm_le (rightSmall eigenvals z Q F S) j).trans hAdj
  have hC' := (matrix_column_norm_le (adjugateDerivative (rightSmall eigenvals z Q F S)
    (rightSmallDerivative eigenvals z Q F S)) j).trans hAdj'
  have hR' := resolventDerivative_norm_cap eigenvals z H (by linarith) hR
  have hTerm₁ := (Matrix.l2_opNorm_mul (resolventDerivative eigenvals z * Q)
    (adjugateColumn (rightSmall eigenvals z Q F S) j)).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hTerm₂ := (Matrix.l2_opNorm_mul (NLAResolventVectorAlgebra.resolvent eigenvals z * Q)
    (columnMatrix (adjugateDerivative (rightSmall eigenvals z Q F S)
      (rightSmallDerivative eigenvals z Q F S)) j)).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  unfold rightVectorDerivative
  calc
    _ ≤ ‖X₀‖ * (‖resolventDerivative eigenvals z‖ * ‖Q‖ *
        ‖adjugateColumn (rightSmall eigenvals z Q F S) j‖ +
        ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ * ‖Q‖ *
        ‖columnMatrix (adjugateDerivative (rightSmall eigenvals z Q F S)
          (rightSmallDerivative eigenvals z Q F S)) j‖) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)) (norm_nonneg _))
    _ ≤ H * ((4 * H ^ 2) * 1 * H ^ (4 * n) + (2 * H) * 1 * H ^ (6 * n)) := by gcongr
    _ = 4 * H ^ (4 * n + 3) + 2 * H ^ (6 * n + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := vector_derivative_numeric_cap hn H hH

theorem leftVectorDerivative_norm_cap {n r s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) (i : Fin s)
    (H : ℝ) (hH : 100 ≤ H) (hW : ‖W₀‖ ≤ H) (hS : ‖S‖ ≤ 1)
    (hR : ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ ≤ 2 * H)
    (hAdj : ‖(leftSmall eigenvals z Q F S).adjugate‖ ≤ H ^ (4 * n))
    (hAdj' : ‖adjugateDerivative (leftSmall eigenvals z Q F S)
      (leftSmallDerivative eigenvals z Q F S)‖ ≤ H ^ (6 * n)) :
    ‖leftVectorDerivative eigenvals z Q F S W₀ i‖ ≤ H ^ (8 * n) := by
  have hD := (adjugateRow_norm_le (leftSmall eigenvals z Q F S) i).trans hAdj
  have hD' := (matrix_row_norm_le (adjugateDerivative (leftSmall eigenvals z Q F S)
    (leftSmallDerivative eigenvals z Q F S)) i).trans hAdj'
  have hR' := resolventDerivative_norm_cap eigenvals z H (by linarith) hR
  have hTerm₁ := (Matrix.l2_opNorm_mul (rowMatrix (adjugateDerivative (leftSmall eigenvals z Q F S)
      (leftSmallDerivative eigenvals z Q F S)) i * Sᴴ) (NLAResolventVectorAlgebra.resolvent eigenvals z)).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hTerm₂ := (Matrix.l2_opNorm_mul (adjugateRow (leftSmall eigenvals z Q F S) i * Sᴴ)
    (resolventDerivative eigenvals z)).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  unfold leftVectorDerivative
  calc
    _ ≤ (‖rowMatrix (adjugateDerivative (leftSmall eigenvals z Q F S)
          (leftSmallDerivative eigenvals z Q F S)) i‖ * ‖Sᴴ‖ * ‖NLAResolventVectorAlgebra.resolvent eigenvals z‖ +
        ‖adjugateRow (leftSmall eigenvals z Q F S) i‖ * ‖Sᴴ‖ * ‖resolventDerivative eigenvals z‖) * ‖W₀‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)) (norm_nonneg _))
    _ ≤ (H ^ (6 * n) * 1 * (2 * H) + H ^ (4 * n) * 1 * (4 * H ^ 2)) * H := by
      rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = 4 * H ^ (4 * n + 3) + 2 * H ^ (6 * n + 2) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := vector_derivative_numeric_cap hn H hH

theorem actual_source_vector_upper_caps {n r s : ℕ} (hn : 2 ≤ n)
    (eigenvals : Fin n → ℂ) (μ z : ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (F : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin n) (Fin s) ℂ)
    (X₀ W₀ : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) (i : Fin s)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) (hr : r ≤ n) (hs : s ≤ n)
    (hAway : ∀ i, μ ≠ eigenvals i) (hReference : ∀ i, ‖μ - eigenvals i‖⁻¹ ≤ H)
    (hQ : ‖Q‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hF : ‖F‖ ≤ H)
    (hX : ‖X₀‖ ≤ H) (hW : ‖W₀‖ ≤ H) (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) :
    ‖rightVector eigenvals z Q F S X₀ j‖ ≤ H ^ (6 * n) ∧
      ‖leftVector eigenvals z Q F S W₀ i‖ ≤ H ^ (6 * n) ∧
      ‖rightVectorDerivative eigenvals z Q F S X₀ j‖ ≤ H ^ (8 * n) ∧
      ‖leftVectorDerivative eigenvals z Q F S W₀ i‖ ≤ H ^ (8 * n) := by
  have hCaps := NLASourceResolventCaps.actual_source_local_upper_caps eigenvals μ z Q F S
    H hH hnH hr hs hAway hReference hQ hS hF hz
  have hR := hCaps.2.1
  have hAdjR := hCaps.2.2.2.2.2.2.1
  have hAdjL := hCaps.2.2.2.2.2.2.2.1
  have hAdjR' := hCaps.2.2.2.2.2.2.2.2.1
  have hAdjL' := hCaps.2.2.2.2.2.2.2.2.2
  exact ⟨rightVector_norm_cap hn eigenvals z Q F S X₀ j H hH hX hQ hR hAdjR,
    leftVector_norm_cap hn eigenvals z Q F S W₀ i H hH hW hS hR hAdjL,
    rightVectorDerivative_norm_cap hn eigenvals z Q F S X₀ j H hH hX hQ hR hAdjR hAdjR',
    leftVectorDerivative_norm_cap hn eigenvals z Q F S W₀ i H hH hW hS hR hAdjL hAdjL'⟩

end NLAResolventVectorUpperCaps

end

/-! Actual source resolvent accuracy: ResolventTrueVectors. -/

noncomputable section

namespace NLAResolventTrueVectors

open Matrix Polynomial WithLp NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAResolventVectorNormLower NLAResolventCofactorSelection NLAResolventVectorDerivatives
open NLAMatrixVectorNormBridge NLAResolventDeterminantDerivative
open scoped BigOperators Matrix.Norms.L2Operator

/-- Only the manuscript's matrix/spectral/Gram hypotheses are stored here.
There is no cofactor, vector, projector, derivative or accuracy-budget field. -/
structure SourceData (n r s : ℕ) where
  B : Matrix (Fin n) (Fin n) ℂ
  X₀ : Matrix (Fin n) (Fin n) ℂ
  W₀ : Matrix (Fin n) (Fin n) ℂ
  eigenvals : Fin n → ℂ
  μ : Fin n → ℂ
  Q : Matrix (Fin n) (Fin r) ℂ
  F : Matrix (Fin r) (Fin s) ℂ
  S : Matrix (Fin n) (Fin s) ℂ
  H : ℝ
  γR : Fin r → ℝ
  γL : Fin s → ℝ
  dimension : 2 ≤ n
  inverse : W₀ * X₀ = 1
  matrix : B = X₀ * ((Matrix.diagonal eigenvals : Matrix (Fin n) (Fin n) ℂ) + Q * F * Sᴴ) * W₀
  factor : B.charpoly = ∏ j, (X - C (μ j))
  simple : B.charpoly.Separable
  matrixNorm : ‖B‖ ≤ 2
  referenceNorm : ∀ j, ‖eigenvals j‖ ≤ 2
  H_large : 100 ≤ H
  dimension_H : (n : ℝ) ^ 4 ≤ H
  rightRank : r ≤ n
  leftRank : s ≤ n
  Q_norm : ‖Q‖ ≤ 1
  S_norm : ‖S‖ ≤ 1
  F_norm : ‖F‖ ≤ H
  X_norm : ‖X₀‖ ≤ H
  W_norm : ‖W₀‖ ≤ H
  gaps : ∀ i j, i ≠ j → ‖μ i - μ j‖⁻¹ ≤ H
  away : ∀ i j, μ i ≠ eigenvals j
  referenceDistances : ∀ i j, ‖μ i - eigenvals j‖⁻¹ ≤ H
  rightGram : Qᴴ * Q = Matrix.diagonal (fun j => (γR j : ℂ))
  leftGram : Sᴴ * S = Matrix.diagonal (fun j => (γL j : ℂ))
  rightGramLower : ∀ j, (1 / 4 : ℝ) ≤ γR j
  leftGramLower : ∀ j, (1 / 4 : ℝ) ≤ γL j

theorem current_root {n r s : ℕ} (D : SourceData n r s) (i : Fin n) :
    D.B.charpoly.eval (D.μ i) = 0 := by
  rw [D.factor, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem current_roots_injective {n r s : ℕ} (D : SourceData n r s) :
    Function.Injective D.μ := by
  have h := D.simple
  rw [D.factor] at h
  exact h.injective_of_prod_X_sub_C

theorem current_root_norm {n r s : ℕ} (D : SourceData n r s) (i : Fin n) : ‖D.μ i‖ ≤ 2 :=
  (NLASpectralBounds.charpoly_root_norm_le_matrix_norm D.B (D.μ i) (current_root D i)).trans D.matrixNorm

theorem selected_true_vector_norm_lower {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n))
    (a b : Fin r) (c d : Fin s)
    (hRightMax : ∀ k l, ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (hLeftMax : ∀ k l, ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖) :
    D.H⁻¹ ^ (8 * n) ≤ ‖rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b‖ ∧
      D.H⁻¹ ^ (8 * n) ≤ ‖leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c‖ := by
  have hCof := actual_source_selected_cofactor_lower D.dimension D.B D.X₀ D.W₀ D.eigenvals D.μ
    D.Q D.F D.S D.inverse D.matrix D.factor D.simple D.matrixNorm D.H D.H_large D.dimension_H
    D.rightRank D.leftRank D.gaps D.referenceNorm D.Q_norm D.S_norm D.F_norm i (D.away i)
    (D.referenceDistances i) z hz a b c d hRightMax hLeftMax
  constructor
  · exact true_right_vector_lower_from_entry D.dimension D.eigenvals (D.μ i) D.Q
      (adjugateColumn (rightSmall D.eigenvals (D.μ i) D.Q D.F D.S) b) D.X₀ D.W₀ D.γR
      D.rightGram D.rightGramLower D.Q_norm D.inverse D.H D.H_large D.W_norm
      (current_root_norm D i) D.referenceNorm (D.away i) a hCof.1
  · exact true_left_vector_lower_from_entry D.dimension D.eigenvals (D.μ i) D.S
      (adjugateRow (leftSmall D.eigenvals (D.μ i) D.Q D.F D.S) c) D.X₀ D.W₀ D.γL
      D.leftGram D.leftGramLower D.S_norm D.inverse D.H D.H_large D.X_norm
      (current_root_norm D i) D.referenceNorm (D.away i) d hCof.2

theorem selected_true_eigenvectors {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n))
    (a b : Fin r) (c d : Fin s)
    (hRightMax : ∀ k l, ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (hLeftMax : ∀ k l, ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖) :
    rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b ≠ 0 ∧
      leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c ≠ 0 ∧
      D.B * rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b =
        D.μ i • rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b ∧
      leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c * D.B =
        D.μ i • leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c := by
  have hLower := selected_true_vector_norm_lower D i z hz a b c d hRightMax hLeftMax
  have hPositive : 0 < D.H⁻¹ ^ (8 * n) := pow_pos (inv_pos.mpr (by linarith [D.H_large])) _
  have hRightNe := norm_pos_iff.mp (hPositive.trans_le hLower.1)
  have hLeftNe := norm_pos_iff.mp (hPositive.trans_le hLower.2)
  have hChar := original_charpoly_eq_coordinates D.B D.X₀ D.W₀ D.eigenvals D.Q D.F D.S D.inverse D.matrix
  have hRoot : (D.μ i • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Matrix.diagonal D.eigenvals + D.Q * D.F * D.Sᴴ)).det = 0 := by
    rw [← characteristic_eval, ← hChar]
    exact current_root D i
  have hSmall := small_determinants_zero_at_eigenvalue D.eigenvals (D.μ i) D.Q D.F D.S (D.away i) hRoot
  refine ⟨hRightNe, hLeftNe, ?_, ?_⟩
  · exact original_right_eigenvector D.eigenvals (D.μ i) D.Q D.F D.S
      (adjugateColumn (rightSmall D.eigenvals (D.μ i) D.Q D.F D.S) b)
      D.B D.X₀ D.W₀ D.inverse D.matrix (D.away i) (adjugateColumn_kernel _ hSmall.1 b)
  · exact original_left_eigenvector D.eigenvals (D.μ i) D.Q D.F D.S
      (adjugateRow (leftSmall D.eigenvals (D.μ i) D.Q D.F D.S) c)
      D.B D.X₀ D.W₀ D.inverse D.matrix (D.away i) (adjugateRow_kernel _ hSmall.2 c)

theorem selected_true_pairing_lower {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n))
    (a b : Fin r) (c d : Fin s)
    (hRightMax : ∀ k l, ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (hLeftMax : ∀ k l, ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖) :
    D.H⁻¹ ^ (18 * n) ≤ ‖(leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c *
      rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b) 0 0‖ := by
  let x := rightVector D.eigenvals (D.μ i) D.Q D.F D.S D.X₀ b
  let y := leftVector D.eigenvals (D.μ i) D.Q D.F D.S D.W₀ c
  let xv : EuclideanSpace ℂ (Fin n) := toLp 2 (fun j => x j 0)
  let yv : EuclideanSpace ℂ (Fin n) := toLp 2 (fun j => y 0 j)
  have hNormX : ‖xv‖ = ‖x‖ := (column_operator_norm_eq_euclidean x).symm
  have hNormY : ‖yv‖ = ‖y‖ := (row_operator_norm_eq_euclidean y).symm
  have hLower := selected_true_vector_norm_lower D i z hz a b c d hRightMax hLeftMax
  have hEigen := selected_true_eigenvectors D i z hz a b c d hRightMax hLeftMax
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hx : xv ≠ 0 := norm_pos_iff.mp (by rw [hNormX]; exact norm_pos_iff.mpr hEigen.1)
  have hRightM : D.B * x = D.μ i • x := hEigen.2.2.1
  have hLeftM : y * D.B = D.μ i • y := hEigen.2.2.2
  have hRight : D.B *ᵥ (fun j => xv j) = D.μ i • (fun j => xv j) := by
    ext j
    have h := congrArg (fun A : Matrix (Fin n) (Fin 1) ℂ => A j 0) hRightM
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, xv] using h
  have hLeft : (fun j => yv j) ᵥ* D.B = D.μ i • (fun j => yv j) := by
    ext j
    have h := congrArg (fun A : Matrix (Fin 1) (Fin n) ℂ => A 0 j) hLeftM
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, yv] using h
  have hGap (j : Fin n) (hji : j ≠ i) : D.H⁻¹ ≤ ‖D.μ i - D.μ j‖ := by
    have hPositive : 0 < ‖D.μ i - D.μ j‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr (fun he => hji ((current_roots_injective D) he).symm))
    simpa only [inv_inv] using (inv_le_inv₀ hHp (inv_pos.mpr hPositive)).mpr (D.gaps i j (Ne.symm hji))
  have hPair := NLASpectralProjectorPairing.pairing_lower_bound D.B D.μ (current_roots_injective D)
    D.factor i xv yv hx hRight hLeft D.H (by linarith [D.H_large]) D.matrixNorm (current_root_norm D) hGap
  have hPair' : (D.H ^ (2 * n))⁻¹ * ‖x‖ * ‖y‖ ≤ ‖(y * x) 0 0‖ := by
    simpa [hNormX, hNormY, Matrix.mul_apply, dotProduct, xv, yv] using hPair
  change D.H⁻¹ ^ (18 * n) ≤ ‖(y * x) 0 0‖
  calc
    _ = (D.H ^ (2 * n))⁻¹ * D.H⁻¹ ^ (8 * n) * D.H⁻¹ ^ (8 * n) := by
      rw [← inv_pow, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ (D.H ^ (2 * n))⁻¹ * ‖x‖ * ‖y‖ := by
      gcongr
      · exact hLower.1
      · exact hLower.2
    _ ≤ _ := hPair'

end NLAResolventTrueVectors

end

/-! Actual source resolvent accuracy: ResolventAccuracyEstimates. -/

noncomputable section

namespace NLAResolventAccuracyEstimates

open NLAResolventCofactorSelection
open scoped Topology

theorem root_accuracy_curve_error {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {n : ℕ} (hn : 1 ≤ n) (f f' : ℂ → G) (μ z : ℂ)
    (H : ℝ) (hH : 100 ≤ H) (a b : ℕ) (hab : a + b = 60)
    (hDeriv : ∀ w, ‖w - μ‖ ≤ (2 * H)⁻¹ → HasDerivAt f (f' w) w)
    (hCap : ∀ w, ‖w - μ‖ ≤ (2 * H)⁻¹ → ‖f' w‖ ≤ H ^ (a * n))
    (hz : ‖z - μ‖ ≤ H⁻¹ ^ (60 * n)) : ‖f z - f μ‖ ≤ H⁻¹ ^ (b * n) := by
  have hHp : 0 < H := by linarith
  have hDisk := hz.trans (source_root_accuracy_mem_disk hn H hH)
  have hMVT : ‖f z - f μ‖ ≤ H ^ (a * n) * ‖z - μ‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Metric.closedBall μ ((2 * H)⁻¹)) (x := μ) (y := z)
    · intro w hw
      exact (hDeriv w (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)).hasDerivWithinAt
    · intro w hw
      exact hCap w (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
    · exact convex_closedBall _ _
    · exact Metric.mem_closedBall_self (by positivity)
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hDisk
  have hExponent : 60 * n = a * n + b * n := by rw [← Nat.add_mul, hab]
  have hProduct : H ^ (a * n) * H⁻¹ ^ (60 * n) = H⁻¹ ^ (b * n) := by
    rw [hExponent, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hHp.ne', one_pow, one_mul]
  exact hMVT.trans (hProduct ▸ mul_le_mul_of_nonneg_left hz (by positivity))

theorem source_small_power_strict_relative {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (H : ℝ) (hH : 100 ≤ H) (hnH : (n : ℝ) ^ 4 ≤ H) :
    H⁻¹ ^ k < (100 * (n : ℝ) ^ 2)⁻¹ := by
  have hHp : 0 < H := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) ^ 2 ≤ H := (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 4)).trans hnH
  have hProduct : 100 * (n : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
  have hSmall : H⁻¹ ^ 2 ≤ (100 * (n : ℝ) ^ 2)⁻¹ := by
    have h := (inv_le_inv₀ (pow_pos hHp 2) (by positivity : 0 < 100 * (n : ℝ) ^ 2)).mpr hProduct
    simpa only [inv_pow] using h
  have hInv0 : 0 ≤ H⁻¹ := inv_nonneg.mpr hHp.le
  have hInv1 : H⁻¹ < 1 := (inv_lt_one₀ hHp).mpr (by linarith)
  calc
    H⁻¹ ^ k ≤ H⁻¹ ^ 3 := pow_le_pow_of_le_one hInv0 hInv1.le hk
    _ < H⁻¹ ^ 2 := by
      rw [pow_succ]
      exact (mul_lt_mul_of_pos_left hInv1 (pow_pos (inv_pos.mpr hHp) 2)).trans_eq (mul_one _)
    _ ≤ _ := hSmall

theorem source_error_strict_relative {G : Type*} [SeminormedAddGroup G]
    {n p q : ℕ} (hn : 1 ≤ n) (hq : 3 ≤ q) (H : ℝ) (hH : 100 ≤ H)
    (hnH : (n : ℝ) ^ 4 ≤ H) (E T : G)
    (hE : ‖E‖ ≤ H⁻¹ ^ (p + q)) (hT : H⁻¹ ^ p ≤ ‖T‖) :
    ‖E‖ < (1 / (100 * (n : ℝ) ^ 2)) * ‖T‖ := by
  have hHp : 0 < H := by linarith
  have hTail := source_small_power_strict_relative hn hq H hH hnH
  calc
    ‖E‖ ≤ H⁻¹ ^ (p + q) := hE
    _ = H⁻¹ ^ p * H⁻¹ ^ q := pow_add _ _ _
    _ < H⁻¹ ^ p * (100 * (n : ℝ) ^ 2)⁻¹ :=
      mul_lt_mul_of_pos_left hTail (pow_pos (inv_pos.mpr hHp) _)
    _ ≤ ‖T‖ * (100 * (n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by rw [one_div, mul_comm]

theorem norm_error_of_vector_error {G : Type*} [SeminormedAddCommGroup G]
    (x y : G) (ε : ℝ) (h : ‖x - y‖ < ε * ‖y‖) : |‖x‖ - ‖y‖| < ε * ‖y‖ :=
  (abs_norm_sub_norm_le x y).trans_lt h

end NLAResolventAccuracyEstimates

end

/-! Actual source resolvent accuracy: ResolventVectorAccuracy. -/

noncomputable section

namespace NLAResolventVectorAccuracy

open Matrix NLAResolventVectorAlgebra NLAResolventVectorDifferentiation
open NLAResolventVectorDerivatives NLAResolventVectorUpperCaps NLAResolventTrueVectors
open NLAResolventAccuracyEstimates NLAResolventVectorNormLower
open scoped Matrix.Norms.L2Operator

def sourceRight {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin r) :
    Matrix (Fin n) (Fin 1) ℂ := rightVector D.eigenvals z D.Q D.F D.S D.X₀ j

def sourceLeft {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (i : Fin s) :
    Matrix (Fin 1) (Fin n) ℂ := leftVector D.eigenvals z D.Q D.F D.S D.W₀ i

def sourcePairing {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin r) (i : Fin s) : ℂ :=
  (sourceLeft D z i * sourceRight D z j) 0 0

def sourcePairingDerivative {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin r) (i : Fin s) : ℂ :=
  (leftVectorDerivative D.eigenvals z D.Q D.F D.S D.W₀ i * sourceRight D z j +
    sourceLeft D z i * rightVectorDerivative D.eigenvals z D.Q D.F D.S D.X₀ j) 0 0

theorem sourcePairing_eq_resolvent_formula {n r s : ℕ} (D : SourceData n r s)
    (z : ℂ) (j : Fin r) (i : Fin s) :
    sourcePairing D z j i = -((adjugateRow (leftSmall D.eigenvals z D.Q D.F D.S) i *
      interactionDerivative D.eigenvals z D.Q D.S *
      adjugateColumn (rightSmall D.eigenvals z D.Q D.F D.S) j) 0 0) := by
  have h := exact_resolvent_pairing D.eigenvals z D.Q D.S
    (adjugateColumn (rightSmall D.eigenvals z D.Q D.F D.S) j)
    (adjugateRow (leftSmall D.eigenvals z D.Q D.F D.S) i) D.X₀ D.W₀ D.inverse
  simpa only [sourcePairing, sourceLeft, sourceRight, leftVector, rightVector, Matrix.neg_apply] using
    congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0) h

theorem sourcePairing_hasDerivAt {n r s : ℕ} (D : SourceData n r s) (z : ℂ)
    (j : Fin r) (i : Fin s) (hAway : ∀ k, z ≠ D.eigenvals k) :
    HasDerivAt (fun w => sourcePairing D w j i) (sourcePairingDerivative D z j i) z := by
  exact matrix_mul_entry_hasDerivAt (fun w => sourceLeft D w i) (fun w => sourceRight D w j)
    (leftVectorDerivative D.eigenvals z D.Q D.F D.S D.W₀ i)
    (rightVectorDerivative D.eigenvals z D.Q D.F D.S D.X₀ j) z
    (leftVector_entry_hasDerivAt D.eigenvals z D.Q D.F D.S D.W₀ i hAway)
    (rightVector_entry_hasDerivAt D.eigenvals z D.Q D.F D.S D.X₀ j hAway) 0 0

theorem source_disk_away {n r s : ℕ} (D : SourceData n r s) (i : Fin n) (z : ℂ)
    (hz : ‖z - D.μ i‖ ≤ (2 * D.H)⁻¹) : ∀ k, z ≠ D.eigenvals k :=
  (NLASourceResolventCaps.actual_source_local_upper_caps D.eigenvals (D.μ i) z D.Q D.F D.S
    D.H D.H_large D.dimension_H D.rightRank D.leftRank (D.away i) (D.referenceDistances i)
    D.Q_norm D.S_norm D.F_norm hz).1

theorem source_disk_vector_caps {n r s : ℕ} (D : SourceData n r s) (i : Fin n) (z : ℂ)
    (j : Fin r) (k : Fin s) (hz : ‖z - D.μ i‖ ≤ (2 * D.H)⁻¹) :
    ‖sourceRight D z j‖ ≤ D.H ^ (6 * n) ∧ ‖sourceLeft D z k‖ ≤ D.H ^ (6 * n) ∧
      ‖rightVectorDerivative D.eigenvals z D.Q D.F D.S D.X₀ j‖ ≤ D.H ^ (8 * n) ∧
      ‖leftVectorDerivative D.eigenvals z D.Q D.F D.S D.W₀ k‖ ≤ D.H ^ (8 * n) :=
  actual_source_vector_upper_caps D.dimension D.eigenvals (D.μ i) z D.Q D.F D.S D.X₀ D.W₀ j k
    D.H D.H_large D.dimension_H D.rightRank D.leftRank (D.away i) (D.referenceDistances i)
    D.Q_norm D.S_norm D.F_norm D.X_norm D.W_norm hz

theorem source_disk_pairing_derivative_cap {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (j : Fin r) (k : Fin s) (hz : ‖z - D.μ i‖ ≤ (2 * D.H)⁻¹) :
    ‖sourcePairingDerivative D z j k‖ ≤ D.H ^ (17 * n) := by
  have hCaps := source_disk_vector_caps D i z j k hz
  have hH0 : 0 ≤ D.H := by linarith [D.H_large]
  unfold sourcePairingDerivative
  calc
    _ ≤ ‖leftVectorDerivative D.eigenvals z D.Q D.F D.S D.W₀ k * sourceRight D z j +
          sourceLeft D z k * rightVectorDerivative D.eigenvals z D.Q D.F D.S D.X₀ j‖ :=
      rectangular_entry_le_operatorNorm _ 0 0
    _ ≤ ‖leftVectorDerivative D.eigenvals z D.Q D.F D.S D.W₀ k‖ * ‖sourceRight D z j‖ +
          ‖sourceLeft D z k‖ * ‖rightVectorDerivative D.eigenvals z D.Q D.F D.S D.X₀ j‖ :=
      (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
    _ ≤ D.H ^ (8 * n) * D.H ^ (6 * n) + D.H ^ (6 * n) * D.H ^ (8 * n) :=
      add_le_add (mul_le_mul hCaps.2.2.2 hCaps.1 (norm_nonneg _) (pow_nonneg hH0 _))
        (mul_le_mul hCaps.2.1 hCaps.2.2.1 (norm_nonneg _) (pow_nonneg hH0 _))
    _ = 2 * D.H ^ (14 * n) := by
      have hFirst : 8 * n + 6 * n = 14 * n := by omega
      have hSecond : 6 * n + 8 * n = 14 * n := by omega
      rw [← pow_add, ← pow_add, hFirst, hSecond]
      ring
    _ ≤ D.H * D.H ^ (14 * n) := mul_le_mul_of_nonneg_right (by linarith [D.H_large]) (by positivity)
    _ = D.H ^ (14 * n + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [D.H_large]) (by have := D.dimension; omega)

theorem source_absolute_vector_pairing_errors {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (j : Fin r) (k : Fin s)
    (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    ‖sourceRight D z j - sourceRight D (D.μ i) j‖ ≤ D.H⁻¹ ^ (52 * n) ∧
      ‖sourceLeft D z k - sourceLeft D (D.μ i) k‖ ≤ D.H⁻¹ ^ (52 * n) ∧
      ‖sourcePairing D z j k - sourcePairing D (D.μ i) j k‖ ≤ D.H⁻¹ ^ (43 * n) := by
  have hn : 1 ≤ n := by have := D.dimension; omega
  refine ⟨?_, ?_, ?_⟩
  · exact root_accuracy_curve_error hn (fun w => sourceRight D w j)
      (fun w => rightVectorDerivative D.eigenvals w D.Q D.F D.S D.X₀ j) (D.μ i) z
      D.H D.H_large 8 52 (by norm_num)
      (fun w hw => rightVector_hasDerivAt D.eigenvals w D.Q D.F D.S D.X₀ j (source_disk_away D i w hw))
      (fun w hw => (source_disk_vector_caps D i w j k hw).2.2.1) hz
  · exact root_accuracy_curve_error hn (fun w => sourceLeft D w k)
      (fun w => leftVectorDerivative D.eigenvals w D.Q D.F D.S D.W₀ k) (D.μ i) z
      D.H D.H_large 8 52 (by norm_num)
      (fun w hw => leftVector_hasDerivAt D.eigenvals w D.Q D.F D.S D.W₀ k (source_disk_away D i w hw))
      (fun w hw => (source_disk_vector_caps D i w j k hw).2.2.2) hz
  · exact root_accuracy_curve_error hn (fun w => sourcePairing D w j k)
      (fun w => sourcePairingDerivative D w j k) (D.μ i) z D.H D.H_large 17 43 (by norm_num)
      (fun w hw => sourcePairing_hasDerivAt D w j k (source_disk_away D i w hw))
      (fun w hw => source_disk_pairing_derivative_cap D i w j k hw) hz

/-- The full relative norm/vector/pairing estimates of source Lemma5.3.
All needed accuracy budgets have been derived from SourceData, not supplied. -/
theorem source_resolvent_vector_accuracy {n r s : ℕ} (D : SourceData n r s)
    (i : Fin n) (z : ℂ) (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n))
    (a b : Fin r) (c d : Fin s)
    (hRightMax : ∀ k l, ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (hLeftMax : ∀ k l, ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖ ≤
      ‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖) :
    ‖sourceRight D z b - sourceRight D (D.μ i) b‖ <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourceRight D (D.μ i) b‖ ∧
      ‖sourceLeft D z c - sourceLeft D (D.μ i) c‖ <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourceLeft D (D.μ i) c‖ ∧
      |‖sourceRight D z b‖ - ‖sourceRight D (D.μ i) b‖| <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourceRight D (D.μ i) b‖ ∧
      |‖sourceLeft D z c‖ - ‖sourceLeft D (D.μ i) c‖| <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourceLeft D (D.μ i) c‖ ∧
      ‖sourcePairing D z b c - sourcePairing D (D.μ i) b c‖ <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourcePairing D (D.μ i) b c‖ ∧
      |‖sourcePairing D z b c‖ - ‖sourcePairing D (D.μ i) b c‖| <
        (1 / (100 * (n : ℝ) ^ 2)) * ‖sourcePairing D (D.μ i) b c‖ := by
  have hn : 1 ≤ n := by have := D.dimension; omega
  have hAbsolute := source_absolute_vector_pairing_errors D i z b c hz
  have hLower := selected_true_vector_norm_lower D i z hz a b c d hRightMax hLeftMax
  have hPairLower := selected_true_pairing_lower D i z hz a b c d hRightMax hLeftMax
  have hRightAbs : ‖sourceRight D z b - sourceRight D (D.μ i) b‖ ≤ D.H⁻¹ ^ (8 * n + 44 * n) := by
    have hExp : 8 * n + 44 * n = 52 * n := by omega
    rw [hExp]
    exact hAbsolute.1
  have hLeftAbs : ‖sourceLeft D z c - sourceLeft D (D.μ i) c‖ ≤ D.H⁻¹ ^ (8 * n + 44 * n) := by
    have hExp : 8 * n + 44 * n = 52 * n := by omega
    rw [hExp]
    exact hAbsolute.2.1
  have hPairAbs : ‖sourcePairing D z b c - sourcePairing D (D.μ i) b c‖ ≤ D.H⁻¹ ^ (18 * n + 25 * n) := by
    have hExp : 18 * n + 25 * n = 43 * n := by omega
    rw [hExp]
    exact hAbsolute.2.2
  have hRight := source_error_strict_relative (p := 8 * n) (q := 44 * n) hn (by omega)
    D.H D.H_large D.dimension_H (sourceRight D z b - sourceRight D (D.μ i) b)
    (sourceRight D (D.μ i) b) hRightAbs hLower.1
  have hLeft := source_error_strict_relative (p := 8 * n) (q := 44 * n) hn (by omega)
    D.H D.H_large D.dimension_H (sourceLeft D z c - sourceLeft D (D.μ i) c)
    (sourceLeft D (D.μ i) c) hLeftAbs hLower.2
  have hPair := source_error_strict_relative (p := 18 * n) (q := 25 * n) hn (by omega)
    D.H D.H_large D.dimension_H (sourcePairing D z b c - sourcePairing D (D.μ i) b c)
    (sourcePairing D (D.μ i) b c) hPairAbs hPairLower
  exact ⟨hRight, hLeft, norm_error_of_vector_error _ _ _ hRight,
    norm_error_of_vector_error _ _ _ hLeft, hPair, norm_error_of_vector_error _ _ _ hPair⟩

theorem fixed_rescaling_preserves_relative_error {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] (α : ℂ) (hα : α ≠ 0)
    (x y : G) (ε : ℝ) (hError : ‖x - y‖ < ε * ‖y‖) :
    ‖α • x - α • y‖ < ε * ‖α • y‖ := by
  calc
    _ = ‖α‖ * ‖x - y‖ := by rw [← smul_sub, norm_smul]
    _ < ‖α‖ * (ε * ‖y‖) := mul_lt_mul_of_pos_left hError (norm_pos_iff.mpr hα)
    _ = _ := by rw [norm_smul]; ring

end NLAResolventVectorAccuracy

end

