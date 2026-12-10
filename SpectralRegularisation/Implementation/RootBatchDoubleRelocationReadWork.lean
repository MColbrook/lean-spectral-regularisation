module

public import SpectralRegularisation.Implementation.RootBatchRankSourceSpatialPortGuardWork

@[expose] public section
noncomputable section
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem relocated_memory_twice (i j:ℕ)(s:MachineState):(relocateState i (relocateState j s)).memory=s.memory:=rfl
theorem relocated_index_twice (i j k:ℕ)(s:MachineState):(relocateState i (relocateState j s)).indices k=s.indices k:=rfl
end NLARootBatch.ReferenceStarter
end
