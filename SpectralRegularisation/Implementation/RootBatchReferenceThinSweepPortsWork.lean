module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinFactorPermanentPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinDirectoryPublicationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode

theorem thin_record_source_ports (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (writeGroupThinRecord left) t s=some f) :
    ∀ k∈permanentSourcePorts,f.indices k=s.indices k := by
  have code : ∀ k∈permanentSourcePorts,programKeepsIndex (writeGroupThinRecord left) k:=by
    cases left <;> unfold programKeepsIndex <;> decide +kernel
  intro k hk;exact execute_keeps_index _ _ _ _ _ (code k hk) ex

theorem group_counter_frame (s : MachineState) :
    (groupStart s).memory=s.memory ∧ (groupStart s).registers=s.registers ∧
    (∀ k,k≠181220 → k≠183048 → (groupStart s).indices k=s.indices k) ∧
    (afterGroup s).memory=s.memory ∧ (afterGroup s).registers=s.registers ∧
    ∀ k,k≠181220 → (afterGroup s).indices k=s.indices k := by
  refine ⟨run_memory _ _,run_reals _ _,?_,rfl,rfl,after_group_index_frame s⟩
  intro k ne1 ne2
  simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_of_ne ne1,Function.update_of_ne ne2]

theorem thin_pass_one_preserved (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (NLABalancedRecoveryStageSequence.sequenceProgram (occupiedFactorProgram left) (writeGroupThinRecord left)) t s=some f) :
    f.indices 183048=s.indices 183048 := by
  apply execute_keeps_index _ _ _ _ _ _ ex
  cases left <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.ReferenceTransport
end
