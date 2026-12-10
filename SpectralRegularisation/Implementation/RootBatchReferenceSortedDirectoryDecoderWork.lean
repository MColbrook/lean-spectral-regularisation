module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryEntryWork
public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortFromExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootBatch.PrecisionGroups NLAFastL1RecordMemory NLANaturalDecoder

/-- Look up one of the five run words at the physical directory pointer. Port 181220 supplies the current group index. -/
def readDirectoryField (offset : ℕ) : Program := [
  .indexLiteral 181221 5 1,.indexMul 181221 181221 181220 2,
  .indexAdd 181221 180013 181221 3,.indexLiteral 181222 offset 4,
  .indexAdd 181221 181221 181222 5,.read 0 181221 6,.halt]

def directoryFieldState (offset : ℕ) (a : MachineState) : MachineState :=
  let addr := a.indices 180013+5*a.indices 181220+offset
  {a with pc:=6, indices:=Function.update (Function.update a.indices 181222 offset) 181221 addr, registers:=Function.update a.registers 0 (a.memory addr)}

theorem read_directory_field (offset : ℕ) (a : MachineState) (pc : a.pc=0) :
    execute (readDirectoryField offset) 6 a=some (directoryFieldState offset a) ∧ Halted (readDirectoryField offset) (directoryFieldState offset a) := by
  constructor
  · simp [execute,step,readDirectoryField,pc,directoryFieldState,Function.update_apply]
    funext i
    by_cases h : i=181221 <;> by_cases k : i=181222 <;> simp [h,k,Function.update_apply]
  · rfl

def decodeDirectoryField (offset : ℕ) := sequenceProgram (readDirectoryField offset) decoderProgram

/-- The checked nineteen-instruction decoder of NaturalDecoderWork returns
the original natural field in index register 1. It uses neither floor nor
a conversion instruction from an arbitrary real into an index register. -/
theorem decode_directory_field (offset z : ℕ) (a : MachineState) (pc : a.pc=0)
    (word : a.memory (a.indices 180013+5*a.indices 181220+offset)=(z:ℝ)) :
    ∃ (t:ℕ) (f:MachineState), execute (decodeDirectoryField offset) t a=some f ∧
      Halted (decodeDirectoryField offset) f ∧ f.indices 1=z ∧ f.memory=a.memory ∧
      (∀ i, 5 ≤ i → i≠181221 → i≠181222 → f.indices i=a.indices i) ∧
      (∀ i, 4 ≤ i → f.registers i=a.registers i) ∧
      t≤16+11*Nat.clog 2 (z+1) := by
  obtain ⟨ep,hp⟩:=read_directory_field offset a pc
  let s := directoryFieldState offset a
  have input : ({s with pc:=0}:MachineState).registers 0=(z:ℝ) := by simpa [s,directoryFieldState] using word
  obtain ⟨u,g,eu,hu,_,cu,out,_,_,_,mem,ix,rx⟩:=decoderProgram_correct z {s with pc:=0} rfl input
  refine ⟨6+1+u,relocateState (readDirectoryField offset).length g,execute_sequence _ _ _ _ _ _ _ ep hp eu,
    halted_sequence _ _ _ hu,out,mem,?_,?_,by omega⟩
  · intro i large x y
    change g.indices i=a.indices i
    simpa [s,directoryFieldState,Function.update_apply,x,y] using ix i large
  · intro i big
    change g.registers i=a.registers i
    simpa [s,directoryFieldState,Function.update_apply,show i ≠ 0 from by omega] using rx i big

end NLARootBatch.ReferenceTransport
end
