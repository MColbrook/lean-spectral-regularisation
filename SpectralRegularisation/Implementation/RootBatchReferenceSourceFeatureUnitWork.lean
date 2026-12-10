module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeatureNormWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem source_feature_unit {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (h:ℕ) (I:GridKey) (c:Fin r) (e:ℕ) (i:Fin d)
    (column:(∑ y:Fin d,Complex.normSq (U y c))≤1):‖cellFeature x U h I c e i‖≤1:=by
  apply (cell_feature_norm x U h I c e i).trans
  have inc:Complex.normSq (U i c)≤∑ y:Fin d,Complex.normSq (U y c):=
    Finset.single_le_sum (fun y _=>Complex.normSq_nonneg (U y c)) (Finset.mem_univ i)
  have square:=inc.trans column
  rw [←Complex.sq_norm] at square
  nlinarith [norm_nonneg (U i c)]
end NLARootBatch.MomentGeometry
end
