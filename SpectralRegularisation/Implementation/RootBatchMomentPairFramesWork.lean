module

public import SpectralRegularisation.Implementation.RootBatchMomentPairEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARealRegisterFrames
def pairMomentIndexPrivate (d : Option ℕ) : Bool :=
  momentArenaIndexPrivate d || match d with
  | none=>true
  | some k=>decide ((185350≤k ∧ k<185357) ∨ (192102≤k ∧ k<192104) ∨ (192420≤k ∧ k<192430))
theorem pair_moment_index_private :
    writePairMoment.all (fun I=>pairMomentIndexPrivate I.indexDestination)=true := by decide +kernel
theorem pair_moment_real_private :
    writePairMoment.all (fun I=>momentArenaRealPrivate (registerDestination I))=true := by decide +kernel
theorem pair_moment_frames {a f : MachineState} {t : ℕ} (ex : execute writePairMoment t a=some f) :
    (∀ k,pairMomentIndexPrivate (some k)=false → f.indices k=a.indices k) ∧
    (∀ k,momentArenaRealPrivate (some k)=false → f.registers k=a.registers k) := by
  constructor
  · intro k outside
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp pair_moment_index_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
  · intro k outside
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound := (List.all_eq_true.mp pair_moment_real_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
#print axioms pair_moment_index_private
#print axioms pair_moment_real_private
#print axioms pair_moment_frames
end NLARootBatch.MomentConstruction
end
