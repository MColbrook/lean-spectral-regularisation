module

public import SpectralRegularisation.Implementation.RootBatchQRSignReopenIndexedCacheWork
public import SpectralRegularisation.Implementation.RootBatchQRSignGroupIntoOriginalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def signRestartScatter : Program:=[.indexLiteral 179011 0 1,.indexLiteral 179014 1 2,.halt]
def signScatterReady (a : MachineState):MachineState:={a with pc:=2,indices:=Function.update (Function.update a.indices 179011 0) 179014 1}
theorem restart_scatter (s : MachineState) (pc : s.pc=0) :
    execute signRestartScatter 2 s=some (signScatterReady s) ∧ Halted signRestartScatter (signScatterReady s):=by
  constructor
  · simp [execute,step,signRestartScatter,signScatterReady,pc]
  · rfl
theorem reopen_query_inputs (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signReopenGroup side) t a=some f) :
    f.indices 179007=a.indices 179007 ∧ f.indices 179008=a.indices 179008 ∧ f.indices 179010=a.indices 179010 ∧
      f.indices 179012=a.indices 179012 ∧ f.indices 179013=a.indices 179013:=by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply execute_keeps_index _ _ _ _ _ _ ex <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
