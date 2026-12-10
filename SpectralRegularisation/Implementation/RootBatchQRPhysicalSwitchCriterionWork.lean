module

public import SpectralRegularisation.Implementation.RootBatchQRPrecisionBranchExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation

theorem qr_switch_iff_new_bits {N j b b0 : ℕ} {a : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ}
    (rank : a.indices 178101=j) (bits : a.indices 178103=b) (old : MatchedQRBank a b0 Q) :
    qrNeedRebuild a ↔ j=0 ∨ b≠b0:=by
  obtain ⟨_,tables,_,_⟩:=old
  have width:=(tables false).bits
  unfold qrNeedRebuild;omega
end NLARootBatch.Packed
end
