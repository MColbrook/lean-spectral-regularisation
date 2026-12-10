module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem cell_feature_norm {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (h:ℕ) (I:GridKey)
    (c:Fin r) (e:ℕ) (i:Fin d):‖cellFeature x U h I c e i‖≤‖U i c‖:=by
  by_cases key:sourceKey (cellWidth h) (x i)=I
  · have hw:=cell_width_positive h
    have near:=source_inside_disk (cellWidth h) (x i) hw
    rw [key] at near
    have ratio:‖(x i-cellCenter (cellWidth h) I)/(cellWidth h:ℂ)‖≤1:=by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
      exact (div_le_one hw).mpr near
    simp only [cellFeature,key,ite_true,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ratio)
  · simp [cellFeature,key]
end NLARootBatch.MomentGeometry
end
