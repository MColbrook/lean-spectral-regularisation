module

public import SpectralRegularisation.Implementation.RootAssemblyMomentActualReferenceIntegerGramsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalGrowingHeadTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
theorem quantized_gram_head_reads {s f:MachineState}{t:ℕ}(go:execute quantizeBothGrams t s=some f):∀ i∈([178111, 178241]:List ℕ),f.indices i=s.indices i:=by
  have valid:avoidsIndexSet quantizeBothGrams ([178111, 178241]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ valid go (by simpa using hi)
end NLARootBatch.MomentConstruction
end
