module

public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLANaturalDecoder NLANaturalIndexCode

def momentReadWord : Program := [.read 0 185240 1,.halt]
def momentPublishNatural : List Assignment := [.literal 185242 0,.add 185241 1 185242]
def momentReadNatural := sequenceProgram momentReadWord
  (sequenceProgram decoderProgram (program momentPublishNatural))

/-- Read a stored source label by the existing kernel-checked binary
decoder. Reading an integer-valued real is not a primitive RAM instruction. -/
theorem moment_read_natural (a : MachineState) (pc : a.pc=0) (label : ℕ)
    (word : a.memory (a.indices 185240)=(label:ℝ)) :
    ∃ t f, execute momentReadNatural t a=some f ∧ Halted momentReadNatural f ∧
      t≤14+11*Nat.clog 2 (label+1) ∧ f.indices 185241=label ∧ f.memory=a.memory ∧
      (∀ k, 5≤k → k≠185241 → k≠185242 → f.indices k=a.indices k) ∧
      (∀ k, 4≤k → f.registers k=a.registers k) := by
  let g := {a with pc:=1, registers:=Function.update a.registers 0 (a.memory (a.indices 185240))}
  have read : execute momentReadWord 1 a=some g := by simp [execute,step,momentReadWord,pc,g]
  have readHalt : Halted momentReadWord g := rfl
  let c := {g with pc:=0}
  have value : c.registers 0=(label:ℝ) := by simpa [c,g] using word
  obtain ⟨u,b,go,hs,_,ct,labelWord,_,_,_,mem,ix,re⟩ := decoderProgram_correct label c rfl value
  let d := {b with pc:=0}
  obtain ⟨publish,publishHalt,_⟩ := program_correct momentPublishNatural d rfl
  let f := relocateState momentReadWord.length
    (relocateState decoderProgram.length (run momentPublishNatural d))
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ read readHalt
    (execute_sequence _ _ _ _ _ _ _ go hs publish),
    halted_sequence _ _ _ (halted_sequence _ _ _ publishHalt),?_,?_,?_,?_,?_⟩
  · change 1+1+(u+1+2)≤_
    omega
  · simpa [f,d,relocateState,momentPublishNatural,run,applyAssignment,destination,NLANaturalIndexCode.value] using labelWord
  · exact mem
  · intro k hk h1 h2
    have keep : f.indices k=b.indices k := by
      simp [f,d,relocateState,momentPublishNatural,run,applyAssignment,destination,NLANaturalIndexCode.value,
        Function.update_of_ne h1,Function.update_of_ne h2]
    exact keep.trans (ix k hk)
  · intro k hk
    exact (congrFun (run_reals momentPublishNatural d) k).trans
      ((re k hk).trans (by simp [c,g,Function.update_of_ne (show k≠0 by omega)]))

end NLARootBatch.MomentConstruction
end
