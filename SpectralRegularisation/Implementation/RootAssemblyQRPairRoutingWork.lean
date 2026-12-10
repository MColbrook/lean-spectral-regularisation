module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

/-- The directory row cursor is its actual completed dimension. -/
def useDirectoryDimension:Program:=[.indexLiteral 178239 0 1,.indexAdd 0 180000 178239 2,.halt]
def routedDimension (s:MachineState):MachineState:={s with pc:=2,indices:=Function.update (Function.update s.indices 178239 0) 0 (s.indices 180000)}
theorem route_directory_dimension (s:MachineState) (pc:s.pc=0):
    execute useDirectoryDimension 2 s=some (routedDimension s) ∧ Halted useDirectoryDimension (routedDimension s):=by
  exact ⟨by simp [useDirectoryDimension,routedDimension,execute,step,pc],rfl⟩

/-- Snapshot the first orientation's physical Q and R addresses, then route
the next start's dimension from the completed QR rank/dimension registers. -/
def storeRightFactorAddresses:Program:=[.indexLiteral 178239 0 1,.indexAdd 178240 178110 178239 2,
  .indexAdd 178241 178111 178239 3,.indexAdd 0 178100 178239 4,.halt]
def savedRight (s:MachineState):MachineState:={s with pc:=4,indices:=Function.update (Function.update
  (Function.update (Function.update s.indices 178239 0) 178240 (s.indices 178110)) 178241 (s.indices 178111)) 0 (s.indices 178100)}
theorem save_right_factor_addresses (s:MachineState) (pc:s.pc=0):
    execute storeRightFactorAddresses 4 s=some (savedRight s) ∧ Halted storeRightFactorAddresses (savedRight s):=by
  exact ⟨by simp [storeRightFactorAddresses,savedRight,execute,step,pc],rfl⟩
end NLARootMixedQR
end
