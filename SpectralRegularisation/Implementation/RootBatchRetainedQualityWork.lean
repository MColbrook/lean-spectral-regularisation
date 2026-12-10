module

public import SpectralRegularisation.Implementation.RootBatchAdoptedComponentsWork
public import SpectralRegularisation.Implementation.RootBatchCorrectedInverseGapWork
public import SpectralRegularisation.Implementation.RootBatchRetainedLabelsWork
public import SpectralRegularisation.Implementation.RootBatchMatchedTruePencilWork

@[expose] public section

/-! The retained set keeps the same original labels. Its query and true
nearest neighbours can have different labels. The final score uses
the actual adopted basis, its inverse row, and its own matched gap. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLASpectralBounds
  NLASourceDiagonalisationAccuracy NLAMatrixVectorNormBridge NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem basis_projector_norm {n : ℕ} (X W : CMatrix n) (i : Fin n) :
    ‖basisProjector X W i‖ = ‖columnMatrix X i‖ * ‖rowMatrix W i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [basisProjector_square_norm,mul_pow,column_norm_square,row_norm_square]

theorem retained_corrected_quality {r s m : ℕ} (p : Parameters) (D : SourceData p.n r s)
    (z : Fin p.n→ℂ) (C : Choices D z) (η : ℝ) (hp : 0≤η) (ho : η≤1)
    (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (W : CMatrix p.n) (inv : W*candidateBasis C=1) (op : ‖W‖≤2*D.H^(32*p.n))
    (score : Fin p.n→ℝ) (flags : Finset (Fin p.n)) (count : flags.card≤m)
    (observed : ∀ i,i∈flags ↔ 4*M p < score i) (accuracy : ∀ i,trueRatio D i/4≤score i) :
    p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,
      trueRatio D i≤16*M p ∧ ‖basisProjector (candidateBasis C) W i‖ / nearestGap z i<24*M p ∧
        ‖basisProjector (candidateBasis C) W i‖ / nearestGap z i<Q p := by
  classical
  have near (i : Fin p.n) : ‖z i-D.μ i‖≤D.H⁻¹^(60*p.n):=(fine i).trans (source_radius_100_le_60 D η hp ho)
  have inj := corrected_labels_injective D z η ho fine
  have old := true_dual_inverse C near
  have rep : D.B=trueBasis C * diagonal D.μ * trueDual C:=by
    rw [←true_basis_eigen_identity C near,Matrix.mul_assoc,old.2,Matrix.mul_one]
  let x:=fun i=>‖columnMatrix (trueBasis C) i‖
  let y:=fun i=>‖rowMatrix (trueDual C) i‖
  let x' :=fun i=>‖columnMatrix (candidateBasis C) i‖
  let y' :=fun i=>‖rowMatrix W i‖
  let g:=fun i=>(nearestGap D.μ i)⁻¹
  let g' :=fun i=>(nearestGap z i)⁻¹
  have values (i : Fin p.n) : trueRatio D i=x i*y i*g i:=by
    rw [trueRatio,←Gather.same_projector D.B (trueBasis C) (trueDual C) D.μ (current_roots_injective D)
      D.factor old.1 rep i,basis_projector_norm,div_eq_mul_inv]
  have positive (i : Fin p.n) : 0≤x i ∧ 0≤y i ∧ 0≤g i ∧ 0≤x' i ∧ 0≤y' i ∧ 0≤g' i:=by
    have d:=(nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index D.dimension i)).1
    have d':=(nearestGap_positive_attained_minimum z inj i (fin_has_other_index D.dimension i)).1
    exact ⟨norm_nonneg _,norm_nonneg _,(inv_pos.mpr d).le,norm_nonneg _,norm_nonneg _,(inv_pos.mpr d').le⟩
  have post (i : Fin p.n) (_ : i∉flags) : x' i≤(11/10)*x i ∧ y' i≤(11/10)*y i ∧ g' i≤(11/10)*g i:=by
    obtain ⟨l,r⟩:=corrected_component_limits C η hp ho fine W inv op i
    exact ⟨l.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
      r.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),corrected_inverse_gap D z η ho fine i⟩
  obtain ⟨card,quality⟩:=retained_card_and_quality p D score flags count observed accuracy x y g x' y' g' values positive post
  refine ⟨card,?_⟩
  intro i hi
  simpa only [basis_projector_norm,div_eq_mul_inv,x',y',g'] using quality i hi

end NLARootBatch
end
