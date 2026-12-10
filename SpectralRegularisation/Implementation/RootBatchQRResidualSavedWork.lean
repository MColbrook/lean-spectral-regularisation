module

public import SpectralRegularisation.Implementation.RootBatchQRSubtractResidualWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem qr_subtract_saved_index {a f : MachineState} {t : ℕ} (ex : execute qrSubtractResidual t a=some f) :
    ∀ k,178100≤k → k≠178152 → f.indices k=a.indices k:=by
  have check : qrSubtractResidual.all (fun op=>match op.indexDestination with
    | none=>true | some k=>decide (k<178100 ∨ k=178152))=true:=by decide +kernel
  intro k hk ne;apply execute_keeps_index _ _ _ _ _ _ ex
  unfold programKeepsIndex;apply List.all_eq_true.mpr;intro op hop;apply decide_eq_true;intro eq
  have valid:=List.all_eq_true.mp check op hop;simp [eq] at valid;omega
end NLARootBatch.Packed
end
