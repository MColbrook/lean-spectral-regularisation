module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSourceFeatureUnitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction
theorem published_feature_support {n d p floor record top h r:ℕ} {x:Fin (n-d)→ℂ} {j:Fin (n-d)}
    {R:ℕ→ℕ→ℂ} {mem:ℕ→ℝ} (w:PublishedWindow p floor record top x h j R mem)
    (U:Fin (n-d)→Fin r→ℂ) (c:Fin r) (e:ℕ) (unit:(∑ z,Complex.normSq (U z c))≤1):
    Function.Injective w.cols.get ∧
    (∀ i,‖cellFeature x U h (sortedRankCell x h j) c e i‖≤2) ∧
    (∀ i,(∀ v:Fin w.cols.length,i≠w.cols.get v)→cellFeature x U h (sortedRankCell x h j) c e i=0):=by
  classical
  refine ⟨?_,fun i=>(source_feature_unit x U h _ c e i unit).trans (by norm_num),?_⟩
  · exact fun a b eq=>w.uniqueC.get_inj_iff.mp eq
  · intro i missed
    have absent: i∉w.cols:=by
      intro hm
      obtain ⟨v,hv⟩:=List.mem_iff_get.mp hm
      exact missed v hv.symm
    exact if_neg (fun e=>(absent ((w.colKeys i).mpr e)))
end NLARootBatch.MomentGeometry
end
