module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 3500000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLARootBatch.Packed

theorem factor_keeps_permanent {s f:MachineState} {t:ℕ} (ex:execute prepareGroupFactor t s=some f):
    ∀ k,184000≤k → f.indices k=s.indices k:=
  execute_keeps_large_indices prepareGroupFactor 184000 t s f (by unfold programIndexWritesBelow;decide +kernel) ex
end NLARootBatch.FactoredPerturbation
end
