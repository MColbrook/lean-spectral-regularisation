module

public import SpectralRegularisation.Implementation.RootBatchMomentAllSingletonRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed NLARealRegisterFrames
def advanceSingletonBeta : List Assignment := [.literal 192519 1,.add 192405 192405 192519]
def singletonBetaStep := sequenceProgram allSingletonRows (program advanceSingletonBeta)
def zeroSingletonBeta : List Assignment := [.literal 192405 0]
def allSingletonProducts := sequenceProgram (program zeroSingletonBeta)
  (Scan.code 192405 192408 singletonBetaStep)
def singletonBetaIndexPrivate (d : Option ℕ) : Bool := singletonRowIndexPrivate d || match d with
  | none=>true
  | some k=>decide (k=192405)
theorem singleton_beta_index_private :
    singletonBetaStep.all (fun I=>singletonBetaIndexPrivate I.indexDestination)=true := by decide +kernel
theorem singleton_beta_real_private :
    singletonBetaStep.all (fun I=>singletonRowRealPrivate (registerDestination I))=true := by decide +kernel
theorem singleton_beta_frames {a f : MachineState} {t : ℕ} (ex : execute singletonBetaStep t a=some f) :
    (∀ k,singletonBetaIndexPrivate (some k)=false → f.indices k=a.indices k) ∧
    (∀ k,singletonRowRealPrivate (some k)=false → f.registers k=a.registers k) := by
  constructor
  · intro k outside
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_beta_index_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
  · intro k outside
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_beta_real_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
#print axioms singleton_beta_index_private
#print axioms singleton_beta_real_private
#print axioms singleton_beta_frames
end NLARootBatch.MomentConstruction
end
