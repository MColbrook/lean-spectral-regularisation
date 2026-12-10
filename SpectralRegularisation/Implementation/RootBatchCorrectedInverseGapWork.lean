module

public import SpectralRegularisation.Implementation.RootBatchScoreWindowWork

@[expose] public section

/-! The manuscript's adopted inverse gap factor follows from its fine
root accuracy and separation parameter. The attaining label for a
queried gap may differ from the one attaining the true gap.
Reuse matched_relative_gap from RootGeneralCorrectionDiscriminantWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLASpectralBounds

theorem pair_ten_elevenths {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (η : ℝ) (ho : η≤1) (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*n)) {i j : Fin n} (ij : i≠j) :
    (10/11)*‖D.μ i-D.μ j‖≤‖z i-z j‖ := by
  have pos : 0<D.H:=by linarith [D.H_large]
  have small : D.H⁻¹≤(1/100:ℝ):=by
    simpa only [one_div] using (inv_le_inv₀ pos (by norm_num : (0:ℝ)<100)).mpr D.H_large
  exact (mul_le_mul_of_nonneg_right (show (10/11:ℝ)≤1-(1/10:ℝ)*D.H⁻¹ by linarith) (norm_nonneg _)).trans
    (NLARootGeneralGenerator.matched_relative_gap D z η ho fine ij)

theorem corrected_labels_injective {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (η : ℝ) (ho : η≤1) (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*n)) : Function.Injective z := by
  intro i j eq
  by_contra ij
  have positive:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>ij (current_roots_injective D h)))
  have gap:=pair_ten_elevenths D z η ho fine ij
  rw [eq,sub_self,norm_zero] at gap
  linarith only [positive,gap]

theorem corrected_inverse_gap {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (η : ℝ) (ho : η≤1) (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*n)) (i : Fin n) :
    (nearestGap z i)⁻¹≤(11/10)*(nearestGap D.μ i)⁻¹ := by
  have other:=fin_has_other_index D.dimension i
  obtain ⟨gp,_,ml⟩:=nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i other
  obtain ⟨zp,⟨j,jne,je⟩,_⟩:=nearestGap_positive_attained_minimum z (corrected_labels_injective D z η ho fine) i other
  have lower : (10/11)*nearestGap D.μ i≤nearestGap z i:=by
    rw [je]
    exact (mul_le_mul_of_nonneg_left (ml j jne) (by norm_num : 0≤(10/11:ℝ))).trans
      (pair_ten_elevenths D z η ho fine jne.symm)
  have read:=(inv_le_inv₀ zp (mul_pos (by norm_num : (0:ℝ)<10/11) gp)).mpr lower
  calc
    _ ≤ ((10/11)*nearestGap D.μ i)⁻¹:=read
    _ = _:=by field_simp

end NLARootBatch
end
