module

public import SpectralRegularisation.Implementation.RootBatchMomentGatherAndStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def momentArenaAddress (a : MachineState) :=
  a.indices 192100+2*(a.indices 192102*a.indices 192101+a.indices 192103)
def routeMomentArena : List Assignment := [.literal 192119 0,
  .add 192110 191100 192119,.add 192111 191101 192119,
  .add 192112 191102 192119,.add 192113 191103 192119,
  .add 191100 192100 192119,.add 191101 192101 192119,
  .add 191102 192102 192119,.add 191103 192103 192119]
def restoreMomentArena : List Assignment := [
  .add 191100 192110 192119,.add 191101 192111 192119,
  .add 191102 192112 192119,.add 191103 192113 192119]
def arenaGatherAndStoreMoment := sequenceProgram (program routeMomentArena)
  (sequenceProgram gatherAndStoreMoment (program restoreMomentArena))
/-- Explicit routing avoids aliasing the source-feature output ports with
the permanent moment-arena ports. Its save/restore is executed and priced. -/
theorem moment_arena_route (a : MachineState) (pc : a.pc=0) :
    let b := {run routeMomentArena a with pc:=0}
    execute (program routeMomentArena) 9 a=some (run routeMomentArena a) ∧
      Halted (program routeMomentArena) (run routeMomentArena a) ∧
      momentStoreAddress b=momentArenaAddress a ∧
      b.indices 192119=0 ∧
      (∀ j,j<4 → b.indices (192110+j)=a.indices (191100+j)) ∧
      b.memory=a.memory := by
  intro b
  obtain ⟨ex,halt,_⟩ := program_correct routeMomentArena a pc
  refine ⟨ex,halt,?_,?_,?_,run_memory _ _⟩
  · simp [b,momentStoreAddress,momentArenaAddress,routeMomentArena,run,applyAssignment,destination,value]
  · simp [b,routeMomentArena,run,applyAssignment,destination,value]
  · intro j hj
    interval_cases j <;> simp [b,routeMomentArena,run,applyAssignment,destination,value]
theorem moment_arena_restore (a b : MachineState)
    (zero : b.indices 192119=0)
    (saved : ∀ j,j<4 → b.indices (192110+j)=a.indices (191100+j)) :
    let f := run restoreMomentArena b
    (∀ j,j<4 → f.indices (191100+j)=a.indices (191100+j)) ∧ f.memory=b.memory := by
  intro f
  constructor
  · intro j hj
    have h0:=saved 0 (by decide);have h1:=saved 1 (by decide)
    have h2:=saved 2 (by decide);have h3:=saved 3 (by decide)
    interval_cases j <;> simp [f,restoreMomentArena,run,applyAssignment,destination,value,zero] at * <;> assumption
  · exact run_memory _ _
#print axioms moment_arena_route
#print axioms moment_arena_restore
end NLARootBatch.MomentConstruction
end
