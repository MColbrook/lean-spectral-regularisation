module

public import SpectralRegularisation.Implementation.RootBatchMomentArenaEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARealRegisterFrames
def momentArenaIndexPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<100000 ∨ (185210≤k ∧ k<185243) ∨
      (185325≤k ∧ k<185397) ∨ (191100≤k ∧ k<191104) ∨ (192110≤k ∧ k<192120))
def momentArenaRealPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<100000 ∨ (185220≤k ∧ k<185222) ∨
      (185330≤k ∧ k<185333) ∨ (185380≤k ∧ k<185385))
theorem moment_arena_index_private :
    arenaGatherAndStoreMoment.all (fun I=>momentArenaIndexPrivate I.indexDestination)=true := by decide +kernel
theorem moment_arena_real_private :
    arenaGatherAndStoreMoment.all (fun I=>momentArenaRealPrivate (registerDestination I))=true := by decide +kernel
theorem moment_arena_frames {a f : MachineState} {t : ℕ} (ex : execute arenaGatherAndStoreMoment t a=some f) :
    (∀ k,momentArenaIndexPrivate (some k)=false → f.indices k=a.indices k) ∧
    (∀ k,momentArenaRealPrivate (some k)=false → f.registers k=a.registers k) := by
  constructor
  · intro k outside
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp moment_arena_index_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
  · intro k outside
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp moment_arena_real_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
#print axioms moment_arena_index_private
#print axioms moment_arena_real_private
#print axioms moment_arena_frames
end NLARootBatch.MomentConstruction
end
