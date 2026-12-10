module

public import SpectralRegularisation.Implementation.BatchedCoreRhsBatchProgramWork

@[expose] public section

/-! A fixed ordinary while-loop over RHS column blocks. Nat22000 is initialized
and advanced by the actual batch kernel; no count or future trace is supplied. -/
noncomputable section
namespace NLABatchedCoreRhsBatchLoopProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def initializeAssignments : List Assignment := [.literal 22000 0]
def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [(program initializeAssignments).length,1,
    (NLABatchedCoreRhsBatchProgram.rhsBatchProgram K scheme).length,1]
def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum
def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))
def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program initializeAssignments)
  | 1 => [.indexBranchLT 22000 18002 (address K scheme 2) (address K scheme 3)]
  | 2 => call K scheme 2 1 (NLABatchedCoreRhsBatchProgram.rhsBatchProgram K scheme)
  | _ => [.halt]
def rhsLoopProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 4).flatMap (block K scheme)

theorem rhsLoopProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rhsLoopProgram K scheme).length=
      (NLAPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length+240 := by
  simp [rhsLoopProgram,List.range_succ,block,call,program_length,initializeAssignments,
    NLABatchedCoreRhsBatchProgram.rhsBatchProgram_length,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLABatchedCoreRhsBatchLoopProgram
