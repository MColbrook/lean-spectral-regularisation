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
def staticLogFields:List ℕ:=[107700,107710,118000,120001,120002,120003,120004]
theorem stationary_gram_addresses {a f:MachineState}{t:ℕ}(go:execute referenceIntegerGrams t a=some f)(i:ℕ)(hi:i∈staticLogFields):
    f.indices i=a.indices i:=by
  have ok:avoidsIndexSet referenceIntegerGrams staticLogFields.contains:=by unfold avoidsIndexSet staticLogFields;decide +kernel
  exact index_set_frame _ _ ok go (by simpa using hi)
theorem stationary_scan_addresses {a f:MachineState}{t:ℕ}(go:execute secondSelector t a=some f)(i:ℕ)(hi:i∈staticLogFields):
    f.indices i=a.indices i:=by
  have ok:avoidsIndexSet secondSelector staticLogFields.contains:=by unfold avoidsIndexSet staticLogFields;decide +kernel
  exact index_set_frame _ _ ok go (by simpa using hi)
end NLARootBatch.Log.Pack
end
