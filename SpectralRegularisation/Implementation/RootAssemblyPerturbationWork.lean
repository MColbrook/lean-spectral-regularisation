module


public import SpectralRegularisation.Implementation.RootAssemblyProjectorCorrectionWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyPerturbation

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The child's absolute error doubles on returning to the parent. The
additional scalar shift gives the stated strict 33δ/1024 trailing error,
including a zero-dimensional summand. -/
theorem trailing_error {ell : ℕ} (H B : Matrix (Fin ell) (Fin ell) ℂ) (z : ℂ) (δ : ℝ)
    (hchild : ‖B - (1/2 : ℂ) • H‖ < δ / 64) (hz : ‖z‖ < δ / 1024) :
    ‖(2 : ℂ) • B + z • 1 - H‖ < 33 * δ / 1024 := by
  have hid : ‖(1 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by simp)
  have hsplit : (2 : ℂ) • B + z • 1 - H =
      (2 : ℂ) • (B - (1/2 : ℂ) • H) + z • 1 := by
    rw [smul_sub,smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul]
    abel
  rw [hsplit]
  have hmul : ‖z • (1 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤ ‖z‖ := by
    rw [norm_smul]; simpa using mul_le_mul_of_nonneg_left hid (norm_nonneg z)
  have hc : ‖(2 : ℂ) • (B - (1/2 : ℂ) • H)‖ < 2 * (δ/64) := by
    rw [norm_smul]; norm_num; linarith
  apply (norm_add_le _ _).trans_lt
  linarith only [hmul,hz,hc]

/-- Changing the trailing block and conjugating back gives a strict
perturbation below δ for the original input, and preserves the norm cap
needed for the next spectral estimates. -/
theorem assembly_error {p ell : ℕ} (A S J : Matrix (Fin p ⊕ Fin ell) (Fin p ⊕ Fin ell) ℂ)
    (G : Matrix (Fin p) (Fin p) ℂ) (C : Matrix (Fin p) (Fin ell) ℂ)
    (H H' : Matrix (Fin ell) (Fin ell) ℂ) (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1/2)
    (hold : ‖S * fromBlocks G C 0 H * J - A‖ < δ/3)
    (hs : ‖S‖ * ‖J‖ ≤ 1.02) (hH : ‖H‖ ≤ 1.02 * (1 + δ/3))
    (hΔ : ‖H' - H‖ < 33 * δ / 1024) :
    ‖S * fromBlocks G C 0 H' * J - A‖ < δ ∧ ‖H'‖ < 2 := by
  let Z := fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin ell) ℂ) 0 (H' - H)
  have hblock : fromBlocks G C 0 H' = fromBlocks G C 0 H + Z := by
    simp [Z,Matrix.fromBlocks_add]
  have hZ : ‖Z‖ ≤ ‖H' - H‖ :=
    (NLARootAssemblyProjectorCorrection.corner_norms G C (H' - H)).2.1
  have hSZ : ‖S * Z * J‖ ≤ 1.02 * ‖H' - H‖ := by
    calc _ ≤ ‖S‖ * ‖Z‖ * ‖J‖ := (Matrix.l2_opNorm_mul _ _).trans
           (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul S Z) (norm_nonneg J))
         _ = (‖S‖ * ‖J‖) * ‖Z‖ := by ring
         _ ≤ _ := mul_le_mul hs hZ (norm_nonneg Z) (by norm_num)
  have heq : S * fromBlocks G C 0 H' * J - A =
     (S * fromBlocks G C 0 H * J - A) + S * Z * J := by
    rw [hblock,Matrix.mul_add,Matrix.add_mul]; abel
  constructor
  · rw [heq]
    apply (norm_add_le _ _).trans_lt
    linarith only [hSZ,hΔ,hold,hδ]
  · have h' := norm_add_le (H' - H) H
    rw [sub_add_cancel] at h'
    linarith only [h',hΔ,hH,hd]

end NLARootAssemblyPerturbation

end
