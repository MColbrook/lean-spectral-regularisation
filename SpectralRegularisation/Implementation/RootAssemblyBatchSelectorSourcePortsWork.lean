module

public import SpectralRegularisation.Implementation.RootAssemblyBatchSourcePortCompositionWork
public import SpectralRegularisation.Implementation.RootAssemblyQOriginalBatchRecordsWork

@[expose] public section
set_option maxRecDepth 90000
set_option maxHeartbeats 5000000
namespace NLARootBatch.Preservation
open NLARootRecurrentSelector
theorem safe_source_selector : Safe secondSelector := by unfold Safe;decide +kernel
end NLARootBatch.Preservation
