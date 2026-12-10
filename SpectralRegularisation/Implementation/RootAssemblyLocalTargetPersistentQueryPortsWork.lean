module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceRowSelectionWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFillSelectedWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
def queryPersistent(side:Bool)(j:ℕ):Prop:=selectSourceI j ∧ filledIndex side j
instance(side:Bool)(j:ℕ):Decidable (queryPersistent side j):=inferInstanceAs (Decidable (_∧_))
theorem query_port_frames (side:Bool)(j:ℕ)(need:j∈allQueryPorts side):
    queryPersistent side j:=by
  have safe:(allQueryPorts side).all (fun i=>decide (queryPersistent side i))=true:=by cases side <;>decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp safe j need)
end NLARootBatch.LocalTarget
end
