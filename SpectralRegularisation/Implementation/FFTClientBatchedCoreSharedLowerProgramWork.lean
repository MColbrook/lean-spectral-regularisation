module

/- Attributed source port of BatchedCoreSharedLowerProgramWork; original pinned source SHA256 137a8044027d7f2c3b72266de3b30c7a6eb843bd57d8279552bf675c8e873c05. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchLoopCallerWork

@[expose] public section

/-! A fixed lower-step program computes the shared first product once,
then executes the whole RHS-column loop. No intermediate table is an input. -/
noncomputable section
namespace NLAFFTClientBatchedCoreSharedLowerProgram
open DeterministicSpectralRegularisation
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [(NLAFFTClientBatchedCoreFirstKernelCode.firstKernelProgram K scheme).length,
    (NLAFFTClientBatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme).length,1]
def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum
def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))
def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (NLAFFTClientBatchedCoreFirstKernelCode.firstKernelProgram K scheme)
  | 1 => call K scheme 1 2 (NLAFFTClientBatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme)
  | _ => [.halt]
def sharedLowerProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 3).flatMap (block K scheme)

theorem sharedLowerProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (sharedLowerProgram K scheme).length=
      (NLAFFTClientBatchedCoreFirstKernelCode.firstKernelProgram K scheme).length+
      (NLAFFTClientBatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme).length+1 := by
  simp [sharedLowerProgram,List.range_succ,block,call,Nat.add_assoc]

end NLAFFTClientBatchedCoreSharedLowerProgram
