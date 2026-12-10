module

public import SpectralRegularisation.Implementation.RootBatchQRSignGatherProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def signReserveArgs : List Assignment:=[.literal 179011 0,.literal 179014 1,.literal 179040 2,.mul 179041 179000 179040,
  .add 179031 31 179041,.mul 179042 179001 179041,.add 31 179031 179042]
def signReserve:=program signReserveArgs
def signReserved (a : MachineState):=run signReserveArgs a

theorem sign_reserve (a : MachineState) (pc : a.pc=0):
    execute signReserve 7 a=some (signReserved a) ∧ Halted signReserve (signReserved a) ∧
      (signReserved a).indices 179011=0 ∧ (signReserved a).indices 179014=1 ∧
      (signReserved a).indices 179031=a.indices 31+2*a.indices 179000 ∧
      (signReserved a).indices 31=(signReserved a).indices 179031+2*(a.indices 179001*a.indices 179000) ∧
      (signReserved a).memory=a.memory ∧
      (∀ k,k≠179011 → k≠179014 → k≠179040 → k≠179041 → k≠179031 → k≠179042 → k≠31 → (signReserved a).indices k=a.indices k):=by
  obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signReserveArgs a pc
  refine ⟨go,hh,?_,?_,?_,?_,run_memory _ _,?_⟩
  · simp [signReserved,signReserveArgs,run,applyAssignment,value,destination]
  · simp [signReserved,signReserveArgs,run,applyAssignment,value,destination]
  · simp [signReserved,signReserveArgs,run,applyAssignment,value,destination,Nat.mul_comm]
  · simp [signReserved,signReserveArgs,run,applyAssignment,value,destination];ring
  · intro k e0 e1 e2 e3 e4 e5 e6
    simp [signReserved,signReserveArgs,run,applyAssignment,destination,Function.update_of_ne e0,Function.update_of_ne e1,
      Function.update_of_ne e2,Function.update_of_ne e3,Function.update_of_ne e4,Function.update_of_ne e5,Function.update_of_ne e6]
end NLARootBatch.Packed
end
