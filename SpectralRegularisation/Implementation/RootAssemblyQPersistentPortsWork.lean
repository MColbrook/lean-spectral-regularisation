module

public import SpectralRegularisation.Implementation.RootAssemblyQSquarePackedWork
public import SpectralRegularisation.Implementation.RootAssemblyQTailFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.TriangularPreparation

def publishPackedQ (left : Bool) := sequenceProgram (program (tailSelect left)) saveTail
def finalQProgram (left : Bool) := sequenceProgram (preparePackedQ left) (publishPackedQ left)
def persistentPorts : List ℕ := [114003,114352,120002,120003,120004,178100,178110,178111,178240,178241,
  180000,180012,180013,181220,183030,183031,183040,183041]
theorem prepare_q_keeps (left : Bool) {s f:MachineState} {t:ℕ} (go:execute (preparePackedQ left) t s=some f)
    (k:ℕ) (hk:k∈persistentPorts) : f.indices k=s.indices k := by
  apply execute_keeps_index _ _ _ _ _ _ go
  have all:∀ j∈persistentPorts,programKeepsIndex (preparePackedQ left) j:=by
    cases left <;> unfold persistentPorts programKeepsIndex <;> decide +kernel
  exact all k hk

theorem final_q_keeps (left : Bool) {s f:MachineState} {t:ℕ} (go:execute (finalQProgram left) t s=some f)
    (k:ℕ) (hk:k∈persistentPorts) : f.indices k=s.indices k := by
  apply execute_keeps_index _ _ _ _ _ _ go
  have all:∀ j∈persistentPorts,programKeepsIndex (finalQProgram left) j:=by
    cases left <;> unfold persistentPorts programKeepsIndex <;> decide +kernel
  exact all k hk
end NLARootBatch.FinalQ
end
