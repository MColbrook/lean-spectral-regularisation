module

public import SpectralRegularisation.Implementation.RootBatchMomentCachedSingletonWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReadListedOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchMomentPairFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.MomentGeometry NLARealRegisterFrames
def publishSingletonLabel : List Assignment := [.literal 192518 0,.add 192501 185241 192518]
def advanceSingletonRow : List Assignment := [.literal 192519 1,.add 192500 192500 192519]
def singletonMomentRowStep := sequenceProgram (readListedOrdinal 190480 192500)
  (sequenceProgram (program publishSingletonLabel)
    (sequenceProgram writeCachedSingletonMoment (program advanceSingletonRow)))
def singletonRowIndexPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<5 ∨ (185211≤k ∧ k<185216) ∨ (185240≤k ∧ k<185243) ∨
      (192102≤k ∧ k<192104) ∨ (192500≤k ∧ k<192502) ∨ (192510≤k ∧ k<192520))
def singletonRowRealPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<4 ∨ (185220≤k ∧ k<185222))
theorem singleton_row_index_private :
    singletonMomentRowStep.all (fun I=>singletonRowIndexPrivate I.indexDestination)=true := by decide +kernel
theorem singleton_row_real_private :
    singletonMomentRowStep.all (fun I=>singletonRowRealPrivate (registerDestination I))=true := by decide +kernel
theorem singleton_row_frames {a f : MachineState} {t : ℕ}
    (ex : execute singletonMomentRowStep t a=some f) :
    (∀ k,singletonRowIndexPrivate (some k)=false → f.indices k=a.indices k) ∧
    (∀ k,singletonRowRealPrivate (some k)=false → f.registers k=a.registers k) := by
  constructor
  · intro k outside
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_row_index_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
  · intro k outside
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_row_real_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
#print axioms singleton_row_index_private
#print axioms singleton_row_real_private
#print axioms singleton_row_frames
end NLARootBatch.MomentConstruction
end
