module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonDiagonalWork
public import SpectralRegularisation.Implementation.RootBatchMomentPairFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed NLARealRegisterFrames
def zeroSingletonDiagonal : List Assignment := [.literal 192501 0]
def advanceSingletonDiagonal : List Assignment := [.literal 192519 1,.add 192501 192501 192519]
def singletonDiagonalStep := sequenceProgram writeSingletonDiagonal (program advanceSingletonDiagonal)
def allSingletonDiagonals := sequenceProgram (program zeroSingletonDiagonal)
  (Scan.code 192501 192407 singletonDiagonalStep)
def singletonDiagonalIndexPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k∈[192511,192512,192515,192516,192102,185211,185212,185214,185215,192501,192519])
def singletonDiagonalRealPrivate (d : Option ℕ) : Bool := match d with
  | none=>true
  | some k=>decide (k<4 ∨ k=185220 ∨ k=185221)
theorem singleton_diagonal_index_private :
    singletonDiagonalStep.all (fun I=>singletonDiagonalIndexPrivate I.indexDestination)=true := by decide +kernel
theorem singleton_diagonal_real_private :
    singletonDiagonalStep.all (fun I=>singletonDiagonalRealPrivate (registerDestination I))=true := by decide +kernel
theorem singleton_diagonal_step_frames {a f : MachineState} {t : ℕ} (ex : execute singletonDiagonalStep t a=some f) :
    (∀ k,singletonDiagonalIndexPrivate (some k)=false → f.indices k=a.indices k) ∧
    (∀ k,singletonDiagonalRealPrivate (some k)=false → f.registers k=a.registers k) := by
  constructor
  · intro k outside
    apply execute_keeps_index _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_diagonal_index_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
  · intro k outside
    apply execute_keeps_real _ _ _ _ _ _ ex
    apply List.all_eq_true.mpr
    intro I member
    have bound:=(List.all_eq_true.mp singleton_diagonal_real_private) I member
    apply decide_eq_true
    intro equal
    rw [equal,outside] at bound
    contradiction
#print axioms singleton_diagonal_index_private
#print axioms singleton_diagonal_real_private
#print axioms singleton_diagonal_step_frames
end NLARootBatch.MomentConstruction
end
