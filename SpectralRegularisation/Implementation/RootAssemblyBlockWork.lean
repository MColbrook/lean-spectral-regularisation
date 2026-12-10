module


public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section

namespace NLARootAssemblyBlocks

open Matrix

/-- The explicit upper unitriangular factor that diagonalises a block matrix
in the two child eigenbases, followed by the block-diagonal basis changes.
The correction divides each transformed cross entry by one cross difference. -/
theorem sylvester_assembly {p ell : ℕ} (v : Fin p → ℂ) (w : Fin ell → ℂ)
    (G X W : Matrix (Fin p) (Fin p) ℂ) (H U V : Matrix (Fin ell) (Fin ell) ℂ)
    (C : Matrix (Fin p) (Fin ell) ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hUV : U * V = 1) (hVU : V * U = 1) (hG : G = X * diagonal v * W)
    (hH : H = U * diagonal w * V) (hsep : ∀ i j, v i ≠ w j) :
    let K := W * C * U
    let D : Matrix (Fin p) (Fin ell) ℂ := fun i j => K i j / (w j - v i)
    let L := fromBlocks X 0 0 U
    let J := fromBlocks W 0 0 V
    let E := fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) D 0 (1 : Matrix (Fin ell) (Fin ell) ℂ)
    let F := fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (-D) 0 (1 : Matrix (Fin ell) (Fin ell) ℂ)
    let Y := L * E
    let Z := F * J
    Y * Z = 1 ∧ Z * Y = 1 ∧ fromBlocks G C 0 H = Y * diagonal (Sum.elim v w) * Z := by
  intro K D L J E F Y Z
  have hD : diagonal v * (-D) + D * diagonal w = K := by
    ext i j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply]
    change v i * -(K i j / (w j - v i)) + K i j / (w j - v i) * w j = K i j
    field_simp [sub_ne_zero.mpr (hsep i j).symm]
    ring
  have hEF : E * F = 1 := by simp [E, F, fromBlocks_multiply]
  have hFE : F * E = 1 := by simp [E, F, fromBlocks_multiply]
  have hLJ : L * J = 1 := by simp [L, J, fromBlocks_multiply, hXW, hUV]
  have hJL : J * L = 1 := by simp [L, J, fromBlocks_multiply, hWX, hVU]
  have hnorm : E * diagonal (Sum.elim v w) * F = fromBlocks (diagonal v) K 0 (diagonal w) := by
    rw [← fromBlocks_diagonal]
    simp only [E,F,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
      Matrix.zero_mul,add_zero,zero_add,hD]
  have hK : X * K * V = C := by
    calc X * K * V = (X * W) * C * (U * V) := by simp only [K, Matrix.mul_assoc]
         _ = C := by simp [hXW, hUV]
  have hactual : L * fromBlocks (diagonal v) K 0 (diagonal w) * J = fromBlocks G C 0 H := by
    simp [L,J,fromBlocks_multiply,hK,hG,hH]
  refine ⟨?_, ?_, ?_⟩
  · calc Y * Z = L * (E * F) * J := by simp only [Y,Z,Matrix.mul_assoc]
         _ = 1 := by rw [hEF, Matrix.mul_one, hLJ]
  · calc Z * Y = F * (J * L) * E := by simp only [Y,Z,Matrix.mul_assoc]
         _ = 1 := by rw [hJL, Matrix.mul_one, hFE]
  · calc fromBlocks G C 0 H = L * (E * diagonal (Sum.elim v w) * F) * J := by
           rw [hnorm, hactual]
         _ = Y * diagonal (Sum.elim v w) * Z := by simp only [Y,Z,Matrix.mul_assoc]

/-- Assembling the child's doubled and translated eigenvalues introduces three
types of pair. A lower bound on each distance times a positive constant also
establishes simplicity, including when one block has fewer than two indices. -/
theorem recursive_pair_gap {p ell : ℕ} (v : Fin p → ℂ) (μ : Fin ell → ℂ) (z : ℂ)
    (Q A B : ℝ) (hlead : ∀ i k, i ≠ k → 1 ≤ Q * ‖v i - v k‖)
    (hchild : ∀ j k, j ≠ k → 1 ≤ A * ‖μ j - μ k‖)
    (hcross : ∀ i j, 1 ≤ B * ‖v i - (2 * μ j + z)‖) :
    let vals := Sum.elim v (fun j => 2 * μ j + z)
    let M := max Q (max (A / 2) B)
    Function.Injective vals ∧ ∀ i k, i ≠ k → 1 / ‖vals i - vals k‖ ≤ M := by
  intro vals M
  have hpair : ∀ i k, i ≠ k → 1 ≤ M * ‖vals i - vals k‖ := by
    intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        exact (hlead i k (fun e => hik (by rw [e]))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      | inr j =>
        exact (hcross i j).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
    | inr j =>
      cases k with
      | inl i =>
        rw [norm_sub_rev]
        exact (hcross i j).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
      | inr k =>
        have hr : ‖vals (Sum.inr j) - vals (Sum.inr k)‖ = 2 * ‖μ j - μ k‖ := by
          change ‖2 * μ j + z - (2 * μ k + z)‖ = _
          rw [show 2 * μ j + z - (2 * μ k + z) = 2 * (μ j - μ k) by ring, norm_mul]
          norm_num
        rw [hr]
        calc 1 ≤ A * ‖μ j - μ k‖ := hchild j k (fun e => hik (by rw [e]))
             _ = (A / 2) * (2 * ‖μ j - μ k‖) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
               (by positivity)
  have hinj : Function.Injective vals := by
    intro i k h
    by_contra hne
    have hp := hpair i k hne
    rw [h, sub_self, norm_zero, mul_zero] at hp
    norm_num at hp
  refine ⟨hinj, ?_⟩
  intro i k hik
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hik)))).mpr (hpair i k hik)

end NLARootAssemblyBlocks
