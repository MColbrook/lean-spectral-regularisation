module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionDiscriminantWork

@[expose] public section

/-! Relative accuracy is needed for each current marked label. The true
and queried Euclidean nearest gaps may be attained at different labels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLASpectralBounds

def withinQuarter (x y : ℝ) : Prop := 3/4*y≤x ∧ x≤5/4*y

theorem pair_quarter {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (near : ∀ j,‖z j-D.μ j‖≤D.H⁻¹^(60*n)) {i j : Fin n} (ij : i≠j) :
    withinQuarter ‖z i-z j‖ ‖D.μ i-D.μ j‖ := by
  have H0 : 0<D.H:=by linarith [D.H_large]
  have I0:=inv_pos.mpr H0
  have tiny : D.H⁻¹≤1/100:=by simpa only [one_div] using (inv_le_inv₀ H0 (by norm_num : (0:ℝ)<100)).mpr D.H_large
  have oldPos:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>ij (current_roots_injective D h)))
  have old := (inv_le_comm₀ oldPos H0).mp (D.gaps i j ij)
  have sz : D.H⁻¹^(60*n) ≤ D.H⁻¹^2 := pow_le_pow_of_le_one I0.le (by linarith) (by have:=D.dimension;omega)
  have each (k : Fin n) : ‖z k-D.μ k‖≤D.H⁻¹^2:=(near k).trans sz
  have both : ‖(z i-z j)-(D.μ i-D.μ j)‖≤2*D.H⁻¹^2:=by
    rw [show (z i-z j)-(D.μ i-D.μ j)=(z i-D.μ i)-(z j-D.μ j) by ring]
    exact (norm_sub_le _ _).trans (by linarith [each i,each j])
  have distance:=(abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans both))
  have loss:=mul_le_mul_of_nonneg_right tiny I0.le
  unfold withinQuarter
  constructor <;> nlinarith only [distance.1,distance.2,loss,old,I0.le]

theorem nearest_quarter {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (near : ∀ j,‖z j-D.μ j‖≤D.H⁻¹^(60*n)) (zi : Function.Injective z) (i : Fin n) :
    withinQuarter (nearestGap z i) (nearestGap D.μ i) := by
  have other:=fin_has_other_index D.dimension i
  obtain ⟨_,⟨j,jne,je⟩,zl⟩:=nearestGap_positive_attained_minimum z zi i other
  obtain ⟨_,⟨k,kne,ke⟩,ml⟩:=nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i other
  constructor
  · rw [je]
    exact (mul_le_mul_of_nonneg_left (ml j jne) (by norm_num : 0≤(3/4:ℝ))).trans
      (pair_quarter D z near jne.symm).1
  · rw [ke]
    exact (zl k kne).trans (pair_quarter D z near kne.symm).2

theorem ratio_four {x y c g X Y C G : ℝ} (X0 : 0<X) (Y0 : 0<Y) (C0 : 0<C) (G0 : 0<G)
    (hx : withinQuarter x X) (hy : withinQuarter y Y) (hc : withinQuarter c C) (hg : withinQuarter g G) :
    (X*Y/(C*G))/4 ≤ x*y/(c*g) ∧ x*y/(c*g) ≤ 4*(X*Y/(C*G)) := by
  have xpos : 0<x:=(mul_pos (by norm_num : 0<(3/4:ℝ)) X0).trans_le hx.1
  have ypos : 0<y:=(mul_pos (by norm_num : 0<(3/4:ℝ)) Y0).trans_le hy.1
  have cp : 0<c:=(mul_pos (by norm_num : 0<(3/4:ℝ)) C0).trans_le hc.1
  have gp : 0<g:=(mul_pos (by norm_num : 0<(3/4:ℝ)) G0).trans_le hg.1
  have lowN:=mul_le_mul hx.1 hy.1 (by positivity) xpos.le
  have hiN:=mul_le_mul hx.2 hy.2 ypos.le (by positivity)
  have lowC:=mul_le_mul hc.1 hg.1 (by positivity) cp.le
  have hiC:=mul_le_mul hc.2 hg.2 gp.le (by positivity)
  have den:=mul_pos C0 G0
  have den':=mul_pos cp gp
  constructor
  · apply (le_div_iff₀ den').2
    have h := mul_le_mul_of_nonneg_left hiC (mul_pos X0 Y0).le
    have h' := mul_le_mul_of_nonneg_right lowN den.le
    field_simp [C0.ne',G0.ne']
    nlinarith only [h,h',mul_nonneg (mul_pos X0 Y0).le den.le]
  · apply (div_le_iff₀ den').2
    have h:=mul_le_mul_of_nonneg_left lowC (mul_pos X0 Y0).le
    have h':=mul_le_mul_of_nonneg_right hiN den.le
    field_simp [C0.ne',G0.ne']
    nlinarith only [h,h',mul_nonneg (mul_pos X0 Y0).le den.le]

end NLARootBatch
end
