module

public import SpectralRegularisation.Implementation.RootAssemblyBatchProtectSortedDirectoryWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchProtectRightQRWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchProtectLeftQRWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchProtectQAllocationWork

@[expose] public section
set_option maxRecDepth 50000
namespace NLARootBatch.Preservation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootMixedQR NLARootBatch.FinalQ NLARootBatch.ReferenceTransport
theorem factor_and_q_safe : Safe actualBatchWithFinalQ := by
  apply safe_sequence _ safe_QAllocation
  apply safe_sequence safe_SortedDirectory
  apply safe_sequence (show Safe useDirectoryDimension by unfold Safe;decide +kernel)
  exact safe_sequence safe_RightQR (safe_sequence (show Safe storeRightFactorAddresses by unfold Safe;decide +kernel) safe_LeftQR)

theorem actual_factor_q_control {a f:MachineState} {t k:ℕ} (run:execute actualBatchWithFinalQ t a=some f)
    (member:k∈savedPorts):f.indices k=a.indices k:=safe_execution factor_and_q_safe run member
end NLARootBatch.Preservation
