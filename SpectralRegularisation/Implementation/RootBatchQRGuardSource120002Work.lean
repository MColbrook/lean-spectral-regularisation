module

public import SpectralRegularisation.Implementation.RootBatchQRPreparePhysicalBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 42000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

theorem qr_prepare_preserves_120002 {a f : MachineState} {t : ℕ} (go : execute qrPrepareBank t a=some f) :
    f.indices 120002=a.indices 120002:=by
  apply execute_keeps_index _ _ _ _ _ _ go
  unfold programKeepsIndex
  decide +kernel
end NLARootBatch.Packed
end
