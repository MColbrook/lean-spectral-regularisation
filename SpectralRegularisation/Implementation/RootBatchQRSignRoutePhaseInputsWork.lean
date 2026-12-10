module

public import SpectralRegularisation.Implementation.RootBatchQRSignPermanentAddressWork
public import SpectralRegularisation.Implementation.RootBatchPencilLoggedPhaseWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def signPhaseRouteArgs : List Assignment:=[.literal 179078 0,.add 131166 179063 179078,.add 131167 130806 179078]
def signPhaseRoute:=program signPhaseRouteArgs
def signPhaseReady (a : MachineState):=run signPhaseRouteArgs a
theorem route_signed_query_to_phase (a : MachineState) (pc : a.pc=0) :
    let f:=signPhaseReady a
    execute signPhaseRoute 3 a=some f ∧ Halted signPhaseRoute f ∧ f.indices 131166=a.indices 179063 ∧
      f.indices 131167=a.indices 130806 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k≠179078 → k≠131166 → k≠131167 → f.indices k=a.indices k:=by
  intro f;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signPhaseRouteArgs a pc
  refine ⟨go,hh,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,signPhaseReady,signPhaseRouteArgs,run,applyAssignment,value,destination]
  · simp [f,signPhaseReady,signPhaseRouteArgs,run,applyAssignment,value,destination]
  · intro k ne1 ne2 ne3;simp [f,signPhaseReady,signPhaseRouteArgs,run,applyAssignment,destination,
      Function.update_of_ne ne1,Function.update_of_ne ne2,Function.update_of_ne ne3]
end NLARootBatch.Packed
end
