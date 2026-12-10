module


public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic

@[expose] public section

namespace NLARootAssemblyProjectorCorrection

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The new off-diagonal spectral-projector coordinates are obtained by
resolving a cross block in the leading and trailing spectral projectors.
This proves the identity directly from the two intertwining equations. -/
theorem corrected_entry {p ell : ℕ} (v w : ℂ)
    (U : Matrix (Fin p) (Fin p) ℂ) (C R : Matrix (Fin p) (Fin ell) ℂ)
    (H Δ T : Matrix (Fin ell) (Fin ell) ℂ)
    (hcomm : U * C = v • R - R * H)
    (heig : (H + Δ) * T = w • T) (hne : v ≠ w) :
    (v - w)⁻¹ • (U * C * T) = R * T + (v - w)⁻¹ • (R * Δ * T) := by
  have hh : H * T = w • T - Δ * T := by
    rw [Matrix.add_mul] at heig
    exact eq_sub_of_add_eq heig
  have hraw : U * C * T = (v - w) • (R * T) + R * Δ * T := by
    rw [hcomm,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hh,Matrix.mul_sub,
      Matrix.mul_smul,sub_smul,Matrix.mul_assoc]
    abel
  rw [hraw,smul_add,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]

/-- Both families of off-diagonal corrections have the same upper bound when
summed over all leading/trailing pairs. This is the weighted-resolvent factor
in eq. `assembly-sum-recurrence`. -/
theorem correction_sum {p ell : ℕ} (v : Fin p → ℂ) (w : Fin ell → ℂ)
    (R : Fin p → Matrix (Fin p) (Fin ell) ℂ) (Δ : Matrix (Fin ell) (Fin ell) ℂ)
    (T : Fin ell → Matrix (Fin ell) (Fin ell) ℂ) (σ : Fin p → ℝ) (A F : ℝ)
    (hA : 0 ≤ A) (hR : ∀ i, ‖R i‖ ≤ A * σ i)
    (hF : ∀ j, (∑ i, σ i / ‖v i - w j‖) ≤ F) :
    (∑ j, ∑ i, ‖(v i - w j)⁻¹ • (R i * Δ * T j)‖) ≤
      ‖Δ‖ * A * F * ∑ j, ‖T j‖ := by
  have hterm (i : Fin p) (j : Fin ell) :
      ‖(v i - w j)⁻¹ • (R i * Δ * T j)‖ ≤
        (σ i / ‖v i - w j‖) * (‖Δ‖ * A * ‖T j‖) := by
    rw [norm_smul,norm_inv]
    calc _ ≤ ‖v i - w j‖⁻¹ * ((A * σ i) * ‖Δ‖ * ‖T j‖) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
             ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _)))
             (norm_nonneg _))
         _ = _ := by ring
  calc _ ≤ ∑ j, ∑ i, (σ i / ‖v i - w j‖) * (‖Δ‖ * A * ‖T j‖) :=
         Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm i j
       _ = ∑ j, (∑ i, σ i / ‖v i - w j‖) * (‖Δ‖ * A * ‖T j‖) := by
         simp only [Finset.sum_mul]
       _ ≤ ∑ j, F * (‖Δ‖ * A * ‖T j‖) := Finset.sum_le_sum fun j _ =>
         mul_le_mul_of_nonneg_right (hF j) (by positivity)
       _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring


private theorem isometry_norm_le_one {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (E : Matrix m n ℂ) (h : E.conjTranspose * E = 1) : ‖E‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by simp)
  have ht := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [h] at ht
  nlinarith [norm_nonneg E]

private theorem norm_sandwich {m n l k : Type} [Fintype m] [Fintype n] [Fintype l] [Fintype k]
    [DecidableEq m] [DecidableEq n] [DecidableEq l] [DecidableEq k]
    (X : Matrix m n ℂ) (M : Matrix n l ℂ) (Y : Matrix l k ℂ)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖X * M * Y‖ ≤ ‖M‖ := by
  calc _ ≤ (‖X‖ * ‖M‖) * ‖Y‖ :=
         (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
       _ ≤ (1 * ‖M‖) * 1 := by gcongr
       _ = _ := by ring

/-- Zero padding a cross block or a trailing diagonal block is contractive
in the spectral norm, as is extraction of the upper-right block. Works also
for zero-dimensional summands. -/
theorem corner_norms {p ell : ℕ} (U : Matrix (Fin p) (Fin p) ℂ)
    (R : Matrix (Fin p) (Fin ell) ℂ) (T : Matrix (Fin ell) (Fin ell) ℂ) :
    ‖(fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) R 0 (0 : Matrix (Fin ell) (Fin ell) ℂ))‖ ≤ ‖R‖ ∧
    ‖(fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 0 0 T)‖ ≤ ‖T‖ ∧
    ‖R‖ ≤ ‖fromBlocks U R 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖ := by
  let I₁ := fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin ell) (Fin p) ℂ)
  let I₂ := fromRows (0 : Matrix (Fin p) (Fin ell) ℂ) (1 : Matrix (Fin ell) (Fin ell) ℂ)
  have h₁ : ‖I₁‖ ≤ 1 := isometry_norm_le_one I₁ (by
    simp [I₁,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows])
  have h₂ : ‖I₂‖ ≤ 1 := isometry_norm_le_one I₂ (by
    simp [I₂,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows])
  have h₁' := (l2_opNorm_conjTranspose I₁).le.trans h₁
  have h₂' := (l2_opNorm_conjTranspose I₂).le.trans h₂
  refine ⟨?_, ?_, ?_⟩
  · have eqn : I₁ * R * I₂.conjTranspose =
        fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) R 0 (0 : Matrix (Fin ell) (Fin ell) ℂ) := by
      dsimp only [I₁,I₂]
      rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]
      simp
    rw [← eqn]
    exact norm_sandwich _ _ _ h₁ h₂'
  · have eqn : I₂ * T * I₂.conjTranspose = fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 0 0 T := by
      dsimp only [I₂]
      rw [fromRows_mul,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]
      simp
    rw [← eqn]
    exact norm_sandwich _ _ _ h₂ h₂'
  · simpa [I₁,I₂,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromBlocks,
      fromCols_mul_fromRows] using norm_sandwich I₁.conjTranspose
        (fromBlocks U R 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)) I₂ h₁' h₂


set_option maxHeartbeats 500000 in
/-- Source projector-sum recurrence before inserting numerical cutoffs.
The two projector families on the left are the leading/trailing diagonal
blocks and their divided cross terms in the triangular coordinates. Both
correction sums are bounded by the same weighted inverse-distance sum. -/
theorem block_projector_sum {p ell : ℕ} (v : Fin p → ℂ) (w : Fin ell → ℂ)
    (U : Fin p → Matrix (Fin p) (Fin p) ℂ) (R : Fin p → Matrix (Fin p) (Fin ell) ℂ)
    (T : Fin ell → Matrix (Fin ell) (Fin ell) ℂ) (C : Matrix (Fin p) (Fin ell) ℂ)
    (H Δ : Matrix (Fin ell) (Fin ell) ℂ) (σ : Fin p → ℝ) (A F : ℝ)
    (hA : 0 ≤ A) (hsep : ∀ i j, v i ≠ w j)
    (hcomm : ∀ i, U i * C = v i • R i - R i * H)
    (heig : ∀ j, (H + Δ) * T j = w j • T j) (hres : ∑ j, T j = 1)
    (hR : ∀ i, ‖fromBlocks (U i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤ A * σ i)
    (hF : ∀ j, (∑ i, σ i / ‖v i - w j‖) ≤ F) :
    let E := fun i j => (v i - w j)⁻¹ • (U i * C * T j)
    let O := fun i => fromBlocks (U i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)
    let S := ∑ i, ‖O i‖
    (∑ i, ‖fromBlocks (U i) (∑ j, E i j) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖) +
      (∑ j, ‖fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (-(∑ i, E i j)) 0 (T j)‖) ≤
      S + (1 + S + 2 * ‖Δ‖ * A * F) * (∑ j, ‖T j‖) := by
  intro E O S
  let D := fun i j => (v i - w j)⁻¹ • (R i * Δ * T j)
  have hentry (i j) : E i j = R i * T j + D i j :=
    corrected_entry _ _ _ _ _ _ _ _ (hcomm i) (heig j) (hsep i j)
  have hRi (i : Fin p) : ‖R i‖ ≤ ‖O i‖ := (corner_norms (U i) (R i) (0 : Matrix (Fin ell) (Fin ell) ℂ)).2.2
  have hD := correction_sum v w R Δ T σ A F hA (fun i => (hRi i).trans (hR i)) hF
  have hY : ‖∑ i, R i‖ ≤ S := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hRi i)
  have hlead (i : Fin p) :
      ‖fromBlocks (U i) (∑ j, E i j) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤
        ‖O i‖ + ∑ j, ‖D i j‖ := by
    have hi : ∑ j, E i j = R i + ∑ j, D i j := by
      simp_rw [hentry,Finset.sum_add_distrib,← Matrix.mul_sum,hres,Matrix.mul_one]
    let P := fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (∑ j, D i j) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)
    have hP : ‖P‖ ≤ ∑ j, ‖D i j‖ :=
      ((corner_norms (U i) (∑ j, D i j) (0 : Matrix (Fin ell) (Fin ell) ℂ)).1).trans
        (norm_sum_le Finset.univ (fun j => D i j))
    calc _ = ‖O i + P‖ := by simp only [O,P,fromBlocks_add,add_zero,hi]
         _ ≤ ‖O i‖ + ‖P‖ := norm_add_le (O i) P
         _ ≤ _ := by gcongr
  have htrail (j : Fin ell) :
      ‖fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (-(∑ i, E i j)) 0 (T j)‖ ≤
        (1 + S) * ‖T j‖ + ∑ i, ‖D i j‖ := by
    let P := fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (-(∑ i, E i j)) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)
    let B := fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 0 0 (T j)
    have hj : ∑ i, E i j = (∑ i, R i) * T j + ∑ i, D i j := by
      simp_rw [hentry,Finset.sum_add_distrib,Matrix.sum_mul]
    have hcross : ‖P‖ ≤ S * ‖T j‖ + ∑ i, ‖D i j‖ := by
      calc ‖P‖ ≤ ‖-(∑ i, E i j)‖ :=
             (corner_norms (0 : Matrix (Fin p) (Fin p) ℂ) (-(∑ i, E i j)) (T j)).1
           _ = ‖(∑ i, R i) * T j + ∑ i, D i j‖ := by rw [norm_neg,hj]
           _ ≤ ‖(∑ i, R i) * T j‖ + ‖∑ i, D i j‖ := norm_add_le _ _
           _ ≤ _ := add_le_add ((l2_opNorm_mul (∑ i, R i) (T j)).trans
             (mul_le_mul_of_nonneg_right hY (norm_nonneg (T j))))
             (norm_sum_le Finset.univ (fun i => D i j))
    calc _ = ‖P + B‖ := by simp only [P,B,fromBlocks_add,zero_add,add_zero]
         _ ≤ (S * ‖T j‖ + ∑ i, ‖D i j‖) + ‖T j‖ := (norm_add_le P B).trans
           (add_le_add hcross ((corner_norms (0 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin ell) ℂ) (T j)).2.1))
         _ = _ := by ring
  have hL := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlead i)
  have hT := Finset.sum_le_sum (s := Finset.univ) (fun j _ => htrail j)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => ‖D i j‖)] at hL
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hT
  change (∑ j,∑ i, ‖D i j‖) ≤ ‖Δ‖ * A * F * ∑ j, ‖T j‖ at hD
  change _ ≤ S + ∑ j,∑ i, ‖D i j‖ at hL
  linarith only [hL,hT,hD]

end NLARootAssemblyProjectorCorrection
