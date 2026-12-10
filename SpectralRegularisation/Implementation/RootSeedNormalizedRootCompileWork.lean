module

public import SpectralRegularisation.Implementation.RootSeedNormalizedRootProgramWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Opaque charged-chain compiler bridge. The concrete pipeline is nonempty
by list constructors; its potentially large instruction lists are not
normalized merely to discharge that structural fact. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedRootCompile
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedNormalizedRootProgram

theorem sources_nonempty : sources ≠ [] := by
  intro h
  cases h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (hTrace : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute seedRootProgram ticks initial=some {final with pc:=size} := by
  exact NLARootChargedChainEndpoint.chain_executes sources size sources_nonempty initial final ticks hp hTrace

end NLARootSeedNormalizedRootCompile
end
