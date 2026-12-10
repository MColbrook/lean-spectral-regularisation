module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLeafWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSFirstDescentWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSResultCopyWork
public import SpectralRegularisation.Implementation.StructuredInverseAfterChildCallerWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def schurArguments : List Assignment := [
  .add 4200 6002 6010,.add 4201 6004 6010,.add 4202 6030 6010,.add 4203 6031 6010,
  .add 4204 6032 6010,.add 4205 6033 6010,.add 4206 6026 6010,.add 4207 6047 6010,
  .add 4208 6034 6010,.add 4209 6035 6010,.add 4210 6028 6010,.add 4211 6048 6010,.add 4212 6036 6010]

def afterArguments : List Assignment := [
  .add 4600 6002 6010,.add 4601 6004 6010,.add 4602 6030 6010,.add 4603 6045 6010,
  .add 4604 6041 6010,.add 4605 6042 6010,.add 4606 6037 6010,.add 4607 6038 6010,
  .add 4608 6039 6010,.add 4609 6040 6010,.add 4610 6044 6010,.add 4611 6028 6010,
  .add 4612 6048 6010,.add 4613 6046 6010,.add 4614 6003 6010]

def firstAfterSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLAStructuredInverseDFSResultCopy.sources false++
  [program schurArguments,NLAStructuredInverseSchurProgram.schurProgram scheme]++
  NLAStructuredInverseDFSChildCopyProgram.sources true++
  [program (NLAStructuredInverseDFSFirstDescent.stageArguments 2)]++
  NLAStructuredInverseDFSDescent.descentSources

def secondAfterSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLAStructuredInverseDFSResultCopy.sources true++
  [program afterArguments,NLAStructuredInverseAfterChildProgram.afterChildProgram scheme,
    program (NLAStructuredInverseDFSFirstDescent.stageArguments 0)]

def blockLengths {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ :=
  [2,programSize (NLAStructuredInverseDFSLeaf.leafSources scheme),
    programSize NLAStructuredInverseDFSFirstDescent.firstDescentSources,
    1,programSize NLAStructuredInverseDFSReturnProgram.returnSources,1,
    programSize (firstAfterSources scheme),programSize (secondAfterSources scheme),1]

def address {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths scheme).take b).sum

def block {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => [.indexMul 6053 6004 6012 (address scheme 0+1),
    .indexBranchLT 6053 6000 (address scheme 2) (address scheme 1)]
  | 1 => chainCode (NLAStructuredInverseDFSLeaf.leafSources scheme) (address scheme 1) (address scheme 3)
  | 2 => chainCode NLAStructuredInverseDFSFirstDescent.firstDescentSources (address scheme 2) (address scheme 0)
  | 3 => [.indexBranchLT 6010 6006 (address scheme 4) (address scheme 8)]
  | 4 => chainCode NLAStructuredInverseDFSReturnProgram.returnSources (address scheme 4) (address scheme 5)
  | 5 => [.indexBranchLT 6001 6012 (address scheme 6) (address scheme 7)]
  | 6 => chainCode (firstAfterSources scheme) (address scheme 6) (address scheme 0)
  | 7 => chainCode (secondAfterSources scheme) (address scheme 7) (address scheme 3)
  | _ => [.halt]

/-- ONE finite program for the fixed rational scheme. Runtime N,w,arrays and
stack metadata are ordinary indices/memory; no indirect-jump opcode is used.
Full recursive execution and clock proofs are separate obligations. -/
def controller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 9).flatMap (block scheme)

def beforeBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 9).take b).flatMap (block scheme)

def afterBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 9).drop (b+1)).flatMap (block scheme)

theorem block_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<9) :
    (block scheme b).length=(blockLengths scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,chainCode_length,programSize]

end NLAStructuredInverseDFSProgram
