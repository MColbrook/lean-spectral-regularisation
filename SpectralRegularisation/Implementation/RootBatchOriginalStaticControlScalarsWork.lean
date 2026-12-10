module

public import SpectralRegularisation.Implementation.RootBatchWholeGramLogPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilRealFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 65536
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARealRegisterFrames NLARootBatch.MomentConstruction NLARootRecurrentSelector
theorem stationary_gram_scalars {a f:MachineState}{t:ℕ}(go:execute referenceIntegerGrams t a=some f)(i:ℕ)(hi:i=90000 ∨ i=106180):f.registers i=a.registers i:=by
  apply execute_keeps_real _ _ _ _ _ _ go
  rcases hi with h|h <;> subst i <;> unfold programKeepsReal <;> decide +kernel
theorem stationary_scan_scalars {a f:MachineState}{t:ℕ}(go:execute secondSelector t a=some f)(i:ℕ)(hi:i=90000 ∨ i=106180):f.registers i=a.registers i:=by
  apply execute_keeps_real _ _ _ _ _ _ go
  rcases hi with h|h <;> subst i <;> unfold programKeepsReal <;> decide +kernel
end NLARootBatch.Log.Pack
end
