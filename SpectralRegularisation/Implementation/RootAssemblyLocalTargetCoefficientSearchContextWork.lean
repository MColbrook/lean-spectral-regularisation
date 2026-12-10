module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTrueNearSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def queryLevelCell(z:ℂ)(h j:ℕ):GridKey:=
  if inList:j<(listStencil 20).length then offsetCell 20 (sourceKey (cellWidth h) z) ((listStencil 20)[j]'inList)
  else sourceKey (cellWidth h) z
theorem coefficient_context_from_search {k n r T M s out raw floor:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}{a:MachineState}(src:NearSource side x U cf z tgt floor a)
    (rec:TargetRecordsAt x (if side then star z else z) T raw (T+1) a)
    (trm:a.indices 190379=s)(maximum:a.indices 191410=M)(output:a.indices 193229=out)(base:a.indices 193170=raw)
    (below:floor≤out)(room:levelOutput out M s (T+1)≤raw):
    CoefficientContext side x cf z tgt T M s out raw (queryLevelCell (if side then star z else z)) a:=by
  have rankEq:savedLowRank side=lowSlotBase side:=by cases side <;>rfl
  refine ⟨trm,maximum,by rw [rankEq];exact src.rank,src.dim,src.target,output,base,room,src.nspan.trans below,
    by rw [rankEq];exact src.hspan.trans below,src.zword,by rw [rankEq];exact src.coefficients,?_⟩
  intro h valid j bound
  have small:j<(listStencil 20).length:=by rwa [(list_stencil 20).2.2]
  simp only [queryLevelCell,dite_eq_left small]
  exact rec h (by omega) j small
end NLARootBatch.LocalTarget
end
