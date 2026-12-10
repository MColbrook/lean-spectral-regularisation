module

public import SpectralRegularisation.Implementation.RootBatchQRPreparePhysicalBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLANodewiseQuotient

theorem QRPreparedBank.input_words {N j b B : ℕ} {a f : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ} {R : Matrix (Fin j) (Fin j) ℂ}
    (prepared : QRPreparedBank a f b B Q R) (live : a.indices 178120+2*N≤a.indices 31)
    (outside : a.indices 178120+2*N≤B ∨ B+8*N≤a.indices 178120) :
    f.indices 178120+2*N≤f.indices 31 ∧ qrWords f (f.indices 178120) N=qrWords a (a.indices 178120) N:=by
  refine ⟨by rw [prepared.source];exact live.trans prepared.frontier,?_⟩
  ext i
  change complexWord f.memory (f.indices 178120+2*i.val)=complexWord a.memory (a.indices 178120+2*i.val)
  rw [prepared.source];unfold complexWord
  have hi:=i.isLt
  rw [prepared.memory _ (by omega) (by rcases outside with l|r <;> omega),
    prepared.memory _ (by omega) (by rcases outside with l|r <;> omega)]
end NLARootBatch.Packed
end
