module

public import SpectralRegularisation.Implementation.BatchedCoreLeafBatchProgramWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreLeafBatchLoopProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [(program NLABatchedCoreLeafBatchProgram.initializeAssignments).length,1,
    (NLABatchedCoreLeafBatchProgram.leafBatchProgram K scheme).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program NLABatchedCoreLeafBatchProgram.initializeAssignments)
  | 1 => [.indexBranchLT 24100 24002 (address K scheme 2) (address K scheme 3)]
  | 2 => call K scheme 2 1 (NLABatchedCoreLeafBatchProgram.leafBatchProgram K scheme)
  | _ => [.halt]

def leafLoopProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 4).flatMap (block K scheme)

theorem leafLoopProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (leafLoopProgram K scheme).length=(NLABatchedCoreLeafBatchProgram.leafBatchProgram K scheme).length+22 := by
  simp [leafLoopProgram,List.range_succ,block,call,program_length,
    NLABatchedCoreLeafBatchProgram.initializeAssignments,NLABatchedCoreLeafBatchProgram.rootAssignments,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLABatchedCoreLeafBatchLoopProgram
