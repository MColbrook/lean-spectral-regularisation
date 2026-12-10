module

public import SpectralRegularisation.Implementation.RootBatchDirectoryVisibleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

/-- The active record has 21 real words. Each group reuses the same temporary
arena above the occupied directory, original data and live sum. -/
def selectGroupArgs : List Assignment := [.literal 132698 21,.mul 132699 132698 133000,
  .add 133005 133001 132699,.literal 132698 0,.add 31 133011 132698]
def selectedGroupState (a : MachineState) : MachineState:={run selectGroupArgs a with pc:=0}

theorem selected_group_addresses (a : MachineState) :
    (selectedGroupState a).indices 133005=a.indices 133001+21*a.indices 133000 ∧
    (selectedGroupState a).indices 31=a.indices 133011 ∧
    (selectedGroupState a).memory=a.memory ∧ (selectedGroupState a).registers=a.registers ∧
    (∀ k,132700≤k → k≠133005 → (selectedGroupState a).indices k=a.indices k) ∧
    ∀ side,(selectedGroupState a).indices (selectedPanel side)=a.indices (selectedPanel side) :=by
  have keep (k : ℕ) (s : k≠133005) (b : k≠31) (c : k≠132698) (d : k≠132699) :
      (selectedGroupState a).indices k=a.indices k:=by
    simp [selectedGroupState,selectGroupArgs,run,applyAssignment,destination,value,Function.update_of_ne s,
      Function.update_of_ne b,Function.update_of_ne c,Function.update_of_ne d]
  refine ⟨?_,?_,run_memory _ _,run_reals _ _,?_,?_⟩
  · simp [selectedGroupState,selectGroupArgs,run,applyAssignment,destination,value]
  · simp [selectedGroupState,selectGroupArgs,run,applyAssignment,destination,value]
  · intro k hk ne;exact keep k ne (by omega) (by omega) (by omega)
  · intro side;apply keep <;> cases side <;> decide
end NLARootBatch.Packed
end
