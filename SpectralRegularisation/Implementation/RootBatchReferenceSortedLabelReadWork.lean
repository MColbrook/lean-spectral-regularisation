module

public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork
public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortFromExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootBatch.PrecisionGroups NLAFastL1RecordMemory NLANaturalDecoder

/-- Look up one of the three field words at the sorted-row pointer. The
index in port 178101 is the QR column being prepared in sorted order. -/
def readField (offset : ℕ) : Program := [
  .indexLiteral 171211 3 1,.indexMul 171211 171211 178101 2,
  .indexAdd 171211 114352 171211 3,.indexLiteral 171212 offset 4,
  .indexAdd 171211 171211 171212 5,.read 0 171211 6,.halt]

def fieldState (offset : ℕ) (a : MachineState) : MachineState :=
  let addr := a.indices 114352+3*a.indices 178101+offset
  {a with pc:=6, indices:=Function.update (Function.update a.indices 171212 offset) 171211 addr, registers:=Function.update a.registers 0 (a.memory addr)}

theorem read_field (offset : ℕ) (a : MachineState) (pc : a.pc=0) :
    execute (readField offset) 6 a=some (fieldState offset a) ∧ Halted (readField offset) (fieldState offset a) := by
  constructor
  · simp [execute,step,readField,pc,fieldState,Function.update_apply]
    funext i
    by_cases h : i=171211 <;> by_cases k : i=171212 <;> simp [h,k,Function.update_apply]
  · rfl

def decodeField (offset : ℕ) := sequenceProgram (readField offset) decoderProgram

/-- The checked nineteen-instruction decoder of NaturalDecoderWork returns
the original natural field in index register 1. It uses neither floor nor
a conversion instruction from an arbitrary real into an index register. -/
theorem decode_field (offset z : ℕ) (a : MachineState) (pc : a.pc=0)
    (word : a.memory (a.indices 114352+3*a.indices 178101+offset)=(z:ℝ)) :
    ∃ (t:ℕ) (f:MachineState), execute (decodeField offset) t a=some f ∧
      Halted (decodeField offset) f ∧ f.indices 1=z ∧ f.memory=a.memory ∧
      (∀ i, 5 ≤ i → i≠171211 → i≠171212 → f.indices i=a.indices i) ∧
      (∀ i, 4 ≤ i → f.registers i=a.registers i) ∧
      t≤16+11*Nat.clog 2 (z+1) := by
  obtain ⟨ep,hp⟩:=read_field offset a pc
  let s := fieldState offset a
  have input : ({s with pc:=0}:MachineState).registers 0=(z:ℝ) := by simpa [s,fieldState] using word
  obtain ⟨u,g,eu,hu,_,cu,out,_,_,_,mem,ix,rx⟩:=decoderProgram_correct z {s with pc:=0} rfl input
  refine ⟨6+1+u,relocateState (readField offset).length g,execute_sequence _ _ _ _ _ _ _ ep hp eu,
    halted_sequence _ _ _ hu,out,mem,?_,?_,by omega⟩
  · intro i large x y
    change g.indices i=a.indices i
    simpa [s,fieldState,Function.update_apply,x,y] using ix i large
  · intro i big
    change g.registers i=a.registers i
    simpa [s,fieldState,Function.update_apply,show i ≠ 0 from by omega] using rx i big

theorem sorted_label_and_bits {n : ℕ} (levels : Fin n → ℕ) (a : MachineState)
    (rows : ReadsRows a.memory (a.indices 114352) (sortedPrecisionRecords levels))
    (i : Fin n) (rank : a.indices 178101=i.val) :
    a.memory (a.indices 114352+3*a.indices 178101+1)=((sortedPermutation levels i).val:ℝ) ∧
    a.memory (a.indices 114352+3*a.indices 178101+2)=((2^(orderedLevel levels i):ℕ):ℝ) := by
  rw [rank]
  exact (sorted_precision_fields levels _ _ rows i).2

end NLARootBatch.ReferenceTransport
end
