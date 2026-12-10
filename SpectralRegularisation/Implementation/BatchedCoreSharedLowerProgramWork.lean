module

public import SpectralRegularisation.Implementation.BatchedCoreFirstKernelCallerWork
public import SpectralRegularisation.Implementation.BatchedCoreRhsBatchLoopCallerWork

@[expose] public section

/-! A fixed lower-step program computes the shared first product once,
then executes the whole RHS-column loop. No intermediate table is an input. -/
noncomputable section
namespace NLABatchedCoreSharedLowerProgram
open DeterministicSpectralRegularisation
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [(NLABatchedCoreFirstKernelCode.firstKernelProgram K scheme).length,
    (NLABatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme).length,1]
def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum
def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))
def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (NLABatchedCoreFirstKernelCode.firstKernelProgram K scheme)
  | 1 => call K scheme 1 2 (NLABatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme)
  | _ => [.halt]
def sharedLowerProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 3).flatMap (block K scheme)

theorem sharedLowerProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (sharedLowerProgram K scheme).length=
      (NLABatchedCoreFirstKernelCode.firstKernelProgram K scheme).length+
      (NLABatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme).length+1 := by
  simp [sharedLowerProgram,List.range_succ,block,call,Nat.add_assoc]

end NLABatchedCoreSharedLowerProgram
