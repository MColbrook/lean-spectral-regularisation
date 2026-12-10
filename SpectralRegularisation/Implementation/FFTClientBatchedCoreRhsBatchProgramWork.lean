module

/- Attributed source port of BatchedCoreRhsBatchProgramWork; original pinned source SHA256 0d5b9859c399250f992255172f34fa41c952aa0a9f11fb6f6b36bf7b07f2e80a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductProgramWork

@[expose] public section

/-! One actual RHS-column batch. The width is computed by subtraction and
a branch, and the shared C1 is consumed without recomputation. Nat22000 is
the ordinary starting column; Nat22000 is advanced by the computed width. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def clipAssignments : List Assignment := [
  .literal 22030 0,.literal 22031 1,.literal 22032 2,.literal 22033 3,.literal 22034 4,
  .sub 22002 18002 22000]
def shortAssignments : List Assignment := [.add 22001 22002 22030]
def fullAssignments : List Assignment := [.add 22001 18003 22030]
def layoutAssignments : List Assignment := [
  .mul 22010 18015 18003,.add 22011 22010 18002,.add 22012 22011 22031,
  .mul 22013 22012 18004,.mul 22014 22034 22013,.add 22015 18051 22014,
  .mul 22016 18002 18016,.mul 22017 18003 22016,
  .mul 22018 22000 18006,.mul 22019 22032 22018,.add 22020 18012 22019]
def gatherAssignments : List Assignment := [
  .add 0 18003 22030,.add 1 18003 22030,.add 2 18002 22030,
  .add 3 18016 22030,.add 4 18016 22030,.literal 5 0,.add 6 22000 22030,
  .add 7 22016 22030,.add 8 18016 22030,.add 9 22017 22030,
  .add 10 22001 22030,.literal 11 0,.add 15 18047 22030,.add 16 22015 22030]
def productAssignments : List Assignment := [
  .add 0 18000 22030,.add 1 18015 22030,.add 2 18003 22030,.add 3 22001 22030,
  .add 4 18016 22030,.add 5 18017 22030,.add 15 18051 22030,.add 16 22015 22030,
  .add 17 18057 22030,.add 18 18014 22030]
def joinAssignments : List Assignment := [
  .add 0 18015 22030,.add 1 22001 22030,.add 2 18017 22030,.add 3 18006 22030,
  .add 4 18004 22030,.add 5 18007 22030,.add 15 18057 22030,.add 16 22020 22030]
def advanceAssignments : List Assignment := [.add 22000 22000 22001]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program clipAssignments).length,1,(program shortAssignments).length,(program fullAssignments).length,
  (program layoutAssignments).length,(program gatherAssignments).length,
  NLABatchedPolynomialWindowProgram.panelProgram.length,(program productAssignments).length,
  (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length,
  (program joinAssignments).length,NLABatchedPolynomialJoinProgram.joinProgram.length,
  (program advanceAssignments).length,1]
def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum
def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))
def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program clipAssignments)
  | 1 => [.indexBranchLT 22002 18003 (address K scheme 2) (address K scheme 3)]
  | 2 => call K scheme 2 4 (program shortAssignments)
  | 3 => call K scheme 3 4 (program fullAssignments)
  | 4 => call K scheme 4 5 (program layoutAssignments)
  | 5 => call K scheme 5 6 (program gatherAssignments)
  | 6 => call K scheme 6 7 NLABatchedPolynomialWindowProgram.panelProgram
  | 7 => call K scheme 7 8 (program productAssignments)
  | 8 => call K scheme 8 9 (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme)
  | 9 => call K scheme 9 10 (program joinAssignments)
  | 10 => call K scheme 10 11 NLABatchedPolynomialJoinProgram.joinProgram
  | 11 => call K scheme 11 12 (program advanceAssignments)
  | _ => [.halt]
def rhsBatchProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 13).flatMap (block K scheme)

theorem rhsBatchProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rhsBatchProgram K scheme).length=
      (NLAFFTClientPolynomialTallSkinnyProgram.tallSkinnyProgram K scheme).length+236 := by
  simp [rhsBatchProgram,List.range_succ,block,call,program_length,
    clipAssignments,shortAssignments,fullAssignments,layoutAssignments,gatherAssignments,
    productAssignments,joinAssignments,advanceAssignments,
    NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLABatchedPolynomialJoinProgram.joinProgram_length,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientBatchedCoreRhsBatchProgram
