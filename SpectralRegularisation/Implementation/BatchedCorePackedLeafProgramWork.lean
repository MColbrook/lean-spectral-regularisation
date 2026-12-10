module

public import SpectralRegularisation.Implementation.BatchedCoreLeafRepackExecutionWork
public import SpectralRegularisation.Implementation.BatchedCoreLeafBatchLoopCallerWork

@[expose] public section

noncomputable section
namespace NLABatchedCorePackedLeafProgram
open DeterministicSpectralRegularisation
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [NLABatchedCoreLeafRepackProgram.repackProgram.length,
    (NLABatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 NLABatchedCoreLeafRepackProgram.repackProgram
  | 1 => call K scheme 1 2 (NLABatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme)
  | _ => [.halt]

def packedLeafProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 3).flatMap (block K scheme)

theorem packedLeafProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (packedLeafProgram K scheme).length=
      (NLABatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme).length+157 := by
  simp [packedLeafProgram,List.range_succ,block,call,NLABatchedCoreLeafRepackProgram.repackProgram_length,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLABatchedCorePackedLeafProgram
