module

/- Attributed source port of BatchedCoreLeafBatchLoopProgramWork; original pinned source SHA256 11e3f74d4a1f109c6de1656e9f78dd05c4f569e198204096ca220a342e647bc1. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchLoopProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [(program NLAFFTClientBatchedCoreLeafBatchProgram.initializeAssignments).length,1,
    (NLAFFTClientBatchedCoreLeafBatchProgram.leafBatchProgram K scheme).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program NLAFFTClientBatchedCoreLeafBatchProgram.initializeAssignments)
  | 1 => [.indexBranchLT 24100 24002 (address K scheme 2) (address K scheme 3)]
  | 2 => call K scheme 2 1 (NLAFFTClientBatchedCoreLeafBatchProgram.leafBatchProgram K scheme)
  | _ => [.halt]

def leafLoopProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 4).flatMap (block K scheme)

theorem leafLoopProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (leafLoopProgram K scheme).length=(NLAFFTClientBatchedCoreLeafBatchProgram.leafBatchProgram K scheme).length+22 := by
  simp [leafLoopProgram,List.range_succ,block,call,program_length,
    NLAFFTClientBatchedCoreLeafBatchProgram.initializeAssignments,NLAFFTClientBatchedCoreLeafBatchProgram.rootAssignments,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientBatchedCoreLeafBatchLoopProgram
