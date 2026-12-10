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
theorem observed_gram_log_reads {s f:MachineState}{t:ℕ}(go:execute observedGramProgram t s=some f):∀ i∈([91010, 130800, 130802, 130803, 130804, 131141, 131202]:List ℕ),f.indices i=s.indices i:=by
  have valid:avoidsIndexSet observedGramProgram ([91010, 130800, 130802, 130803, 130804, 131141, 131202]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ valid go (by simpa using hi)
theorem quantized_gram_log_reads {s f:MachineState}{t:ℕ}(go:execute quantizeBothGrams t s=some f):∀ i∈([91010, 130800, 130802, 130803, 130804, 131141, 131202]:List ℕ),f.indices i=s.indices i:=by
  have valid:avoidsIndexSet quantizeBothGrams ([91010, 130800, 130802, 130803, 130804, 131141, 131202]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ valid go (by simpa using hi)
end NLARootBatch.MomentConstruction
end
