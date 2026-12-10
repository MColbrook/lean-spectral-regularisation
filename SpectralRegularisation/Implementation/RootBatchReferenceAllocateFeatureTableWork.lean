module

public import SpectralRegularisation.Implementation.RootBatchReferenceSourceStreamFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open NLANaturalIndexCode DeterministicSpectralRegularisation

def allocateFeatureTable (side:Bool):List Assignment:=[
  .literal 191102 0,.literal 191103 0,.add 191100 31 191102,.add 191106 (savedLowRank side) 191102,
  .add 191105 190379 191102,.mul 180012 190483 191106,.mul 191107 180012 191105,
  .add 31 31 191107,.add 31 31 191107]
def featureSetupChanges:List ℕ:=[191102,191103,191100,191106,191105,180012,191107,31]
theorem allocate_feature_table (side:Bool) (a:MachineState):
    let f:=run (allocateFeatureTable side) a
    let r:=a.indices (savedLowRank side)
    let rows:=a.indices 190483
    let s:=a.indices 190379
    f.indices 191102=0 ∧ f.indices 191103=0 ∧ f.indices 191100=a.indices 31 ∧
      f.indices 191106=r ∧ f.indices 191105=s ∧ f.indices 180012=rows*r ∧
      f.indices 31=a.indices 31+2*((rows*r)*s) ∧ ∀ q,q∉featureSetupChanges → f.indices q=a.indices q:=by
  intro f r rows s
  have keep(q:ℕ)(ok:q∉featureSetupChanges):f.indices q=a.indices q:=by
    simp [featureSetupChanges] at ok
    cases side <;> simp [f,allocateFeatureTable,run,applyAssignment,destination,value,Function.update_apply,ok,savedLowRank]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,keep⟩ <;> cases side <;>
    simp [f,r,rows,s,allocateFeatureTable,run,applyAssignment,destination,value,savedLowRank,two_mul,Nat.add_assoc]
end NLARootBatch.MomentGeometry
end
