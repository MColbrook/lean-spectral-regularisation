module

/- Attributed source port of BatchedCorePackedLeafProgramWork; original pinned source SHA256 c8a608b3723073482c2df1a405e19a2454f1375830f10d036c5c7ba722b4a1f2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCorePackedLeafProgram
open DeterministicSpectralRegularisation
variable {q R : ℕ}

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [NLAFFTClientBatchedCoreLeafRepackProgram.repackProgram.length,
    (NLAFFTClientBatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 NLAFFTClientBatchedCoreLeafRepackProgram.repackProgram
  | 1 => call K scheme 1 2 (NLAFFTClientBatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme)
  | _ => [.halt]

def packedLeafProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 3).flatMap (block K scheme)

theorem packedLeafProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (packedLeafProgram K scheme).length=
      (NLAFFTClientBatchedCoreLeafBatchLoopProgram.leafLoopProgram K scheme).length+157 := by
  simp [packedLeafProgram,List.range_succ,block,call,NLAFFTClientBatchedCoreLeafRepackProgram.repackProgram_length,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientBatchedCorePackedLeafProgram
