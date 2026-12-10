module

public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem AtlasInput.restate {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a f:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (v:AtlasInput bk feat old a)(idx:f.indices=a.indices)(mem:f.memory=a.memory):AtlasInput bk feat old f:=by
  refine ⟨v.featuresDone,v.featureEnd,v.productsEnd,v.sameFeatures,v.products,v.npos,v.unit,v.radius,?_,v.topOld,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact v.space.transport (fun z _=>congrFun idx z) (fun z _=>congrFun mem z)
  all_goals simp only [idx,mem]
  all_goals first | exact v.sourceWords | exact v.frozen | exact v.tickets | exact v.directory | exact v.dimension | exact v.featureWidth | exact v.featureBase | exact v.prodBase | exact v.prodStride | exact v.scheduleStride | exact v.oldLive | exact v.arena | exact v.positive | exact v.capacity | exact v.scheduleRoom
end NLARootBatch.MomentGeometry
end
