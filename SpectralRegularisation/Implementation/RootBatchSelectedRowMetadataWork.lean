module

public import SpectralRegularisation.Implementation.RootBatchOpenSelectedSceneWork
public import SpectralRegularisation.Implementation.RootBatchInitializedQRPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 120000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def selectedPersistent (k : ℕ) : Bool:=decide (k=143010 ∨ k=176997 ∨ (177000≤k ∧ k<177020) ∨ k=177027)
theorem selected_row_frame (left : Bool) {a f : MachineState} {t : ℕ}
    (ex : execute (sequenceProgram (openSelectedScene left) (initializedQRRow left)) t a=some f) :
    ∀ k,selectedPersistent k=true → f.indices k=a.indices k :=by
  have check : (sequenceProgram (openSelectedScene left) (initializedQRRow left)).all (fun op=>
    match op.indexDestination with | none=>true | some k=>!(selectedPersistent k))=true:=by
    cases left <;> decide +kernel
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ ex
  unfold programKeepsIndex;apply List.all_eq_true.mpr
  intro op hop;apply decide_eq_true;intro eq
  have safe:=List.all_eq_true.mp check op hop
  simp [eq,hk] at safe
theorem inactive_compact_panel (left : Bool) {a f : MachineState} {t : ℕ}
    (ex : execute (sequenceProgram (openSelectedScene left) (initializedQRRow left)) t a=some f) :
    f.indices (selectedPanel (!left))=a.indices (selectedPanel (!left)) :=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  cases left <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
