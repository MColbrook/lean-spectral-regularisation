module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrepareRecordedGroupWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryFromSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def signBeginCacheArgs : List Assignment:=[.literal 181220 0,.literal 181239 1,.add 179050 31 181220]
def signBeginCache:=program signBeginCacheArgs
def signBegunCache (s : MachineState):=run signBeginCacheArgs s

theorem begin_sign_cache (a : MachineState) (pc : a.pc=0):
    execute signBeginCache 3 a=some (signBegunCache a) ∧ Halted signBeginCache (signBegunCache a) ∧
      (signBegunCache a).indices 181220=0 ∧ (signBegunCache a).indices 181239=1 ∧ (signBegunCache a).indices 179050=a.indices 31 ∧
      (signBegunCache a).memory=a.memory ∧ (signBegunCache a).registers=a.registers ∧
      ∀ k,k≠181220 → k≠181239 → k≠179050 → (signBegunCache a).indices k=a.indices k:=by
  obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signBeginCacheArgs a pc
  refine ⟨go,hh,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [signBegunCache,signBeginCacheArgs,run,applyAssignment,value,destination]
  · simp [signBegunCache,signBeginCacheArgs,run,applyAssignment,value,destination]
  · simp [signBegunCache,signBeginCacheArgs,run,applyAssignment,value,destination]
  · intro k h0 h1 h2;simp [signBegunCache,signBeginCacheArgs,run,applyAssignment,destination,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]
end NLARootBatch.Packed
end
