module

public import SpectralRegularisation.Implementation.RootBatchSelectedRowMetadataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def selectedResetArgs : List Assignment :=
  [.literal 143010 0,.add 130857 177018 143010,.add 130858 177019 143010]
def resetSelected (a : MachineState) : MachineState:={run selectedResetArgs a with pc:=0}
theorem selected_reset (a : MachineState) (pc : a.pc=0) :
    execute (program selectedResetArgs) 3 a=some (run selectedResetArgs a) ∧
    Halted (program selectedResetArgs) (run selectedResetArgs a) ∧
    (resetSelected a).memory=a.memory ∧ (resetSelected a).indices 143010=0 ∧
    (∀ side,(resetSelected a).indices (selectedPanel side)=a.indices (sourcePort side 177018)) ∧
    ∀ k,selectedPersistent k=true → k≠143010 → (resetSelected a).indices k=a.indices k:=by
  obtain ⟨ex,hh,_⟩:=program_correct selectedResetArgs a pc
  refine ⟨ex,hh,run_memory _ _,?_,?_,?_⟩
  · simp [resetSelected,selectedResetArgs,run,applyAssignment,destination,value]
  · intro side;cases side <;> simp [selectedPanel,sourcePort,resetSelected,selectedResetArgs,run,applyAssignment,destination,value]
  · intro k use ne
    have spec : k=143010 ∨ k=176997 ∨ (177000≤k ∧ k<177020) ∨ k=177027 := of_decide_eq_true use
    have e1 : k≠130857:=by omega
    have e2 : k≠130858:=by omega
    simp [resetSelected,selectedResetArgs,run,applyAssignment,destination,value,Function.update_of_ne ne,Function.update_of_ne e1,Function.update_of_ne e2]
end NLARootBatch.Packed
end
