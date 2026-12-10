module

public import SpectralRegularisation.Implementation.RootBatchGramRowEstimatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators

/-- The moment construction permits Gram entries of modulus sixteen,
the bound obtained from the checked R-column norm bound four. -/
theorem triple_rounding_error (u v g uq vq gq : ℂ) (ε : ℝ)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (hg : ‖g‖ ≤ 16)
    (eu : ‖uq-u‖ ≤ ε) (ev : ‖vq-v‖ ≤ ε) (eg : ‖gq-g‖ ≤ ε) :
    ‖star uq*gq*vq-star u*g*v‖ ≤ 128*ε := by
  have qv : ‖vq‖ ≤ 3 := by
    calc
      _ = ‖(vq-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ ‖vq-v‖+‖v‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have qg : ‖gq‖ ≤ 17 := by
    calc
      _ = ‖(gq-g)+g‖ := by rw [sub_add_cancel]
      _ ≤ ‖gq-g‖+‖g‖ := norm_add_le _ _
      _ ≤ 17 := by linarith
  have identity : star uq*gq*vq-star u*g*v =
      star (uq-u)*gq*vq+star u*(gq-g)*vq+star u*g*(vq-v) := by
    simp only [star_sub]
    ring
  rw [identity]
  calc
    _ ≤ ‖star (uq-u)*gq*vq‖+‖star u*(gq-g)*vq‖+‖star u*g*(vq-v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε*17*3+2*ε*3+2*16*ε := by
      simp only [norm_mul, norm_star]
      gcongr
    _ ≤ 128*ε := by nlinarith

/-- Quantization of the two features and the fixed Gram block is uniform
over every pair of source positions, including empty source sets. -/
theorem finite_moment_rounding_error {n : ℕ}
    (u v uq vq : Fin n → ℂ) (G Gq : Fin n → Fin n → ℂ) (ε : ℝ)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hv : ∀ i, ‖v i‖ ≤ 2)
    (hg : ∀ i j, ‖G i j‖ ≤ 16)
    (eu : ∀ i, ‖uq i-u i‖ ≤ ε) (ev : ∀ i, ‖vq i-v i‖ ≤ ε)
    (eg : ∀ i j, ‖Gq i j-G i j‖ ≤ ε) :
    ‖(∑ i, ∑ j, star (uq i)*Gq i j*vq j)-
      (∑ i, ∑ j, star (u i)*G i j*v j)‖ ≤ 128*(n:ℝ)^2*ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, ‖star (uq i)*Gq i j*vq j-star (u i)*G i j*v j‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 128*ε := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact triple_rounding_error _ _ _ _ _ _ ε ε0 ε1 (hu i) (hv j) (hg i j) (eu i) (ev j) (eg i j)
    _ = 128*(n:ℝ)^2*ε := by simp; ring

end NLARootBatch.MomentConstruction
end
