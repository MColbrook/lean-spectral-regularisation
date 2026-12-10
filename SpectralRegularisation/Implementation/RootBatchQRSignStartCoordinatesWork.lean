module

public import SpectralRegularisation.Implementation.RootBatchQRSignOrientationBankWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def queryRawPort (side : Bool):ℕ:=if side then 179063 else 179062
def queryNomPort (side : Bool):ℕ:=if side then 130806 else 130805
def queryCoordinatePort (side : Bool):ℕ:=if side then 130804 else 130803
def signStartQueryArgs (side : Bool):List Assignment:=[
  .literal 181220 0,.literal 181239 1,.add 179050 (referenceSignCachePort side) 181220,
  .add 179007 (queryRawPort side) 181220,.add 179008 (queryNomPort side) 181220,
  .add 179013 31 181220,.add (queryCoordinatePort side) 31 181220,.add 179077 180000 180000,.add 31 31 179077]
def signStartQuery (side : Bool):=program (signStartQueryArgs side)
def signStartedQuery (side : Bool) (s : MachineState):=run (signStartQueryArgs side) s
theorem start_signed_query (side : Bool) (a : MachineState) (pc : a.pc=0):
    let f:=signStartedQuery side a
    execute (signStartQuery side) 9 a=some f ∧ Halted (signStartQuery side) f ∧ f.indices 181220=0 ∧ f.indices 181239=1 ∧
      f.indices 179050=a.indices (referenceSignCachePort side) ∧ f.indices 179007=a.indices (queryRawPort side) ∧
      f.indices 179008=a.indices (queryNomPort side) ∧ f.indices 179013=a.indices 31 ∧ f.indices (queryCoordinatePort side)=a.indices 31 ∧
      f.indices 31=a.indices 31+2*a.indices 180000 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k∉[181220,181239,179050,179007,179008,179013,179077,31,queryCoordinatePort side] → f.indices k=a.indices k:=by
  intro f;obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct (signStartQueryArgs side) a pc
  refine ⟨go,hh,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (cases side <;> simp [f,signStartedQuery,signStartQueryArgs,queryRawPort,queryNomPort,queryCoordinatePort,referenceSignCachePort,
      run,applyAssignment,value,destination,two_mul,Nat.add_assoc] <;> done)
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=hk
  simp [f,signStartedQuery,signStartQueryArgs,run,applyAssignment,destination,Function.update_of_ne h1,Function.update_of_ne h2,
    Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5,Function.update_of_ne h6,Function.update_of_ne h7,
    Function.update_of_ne h8,Function.update_of_ne h9]
end NLARootBatch.Packed
end
