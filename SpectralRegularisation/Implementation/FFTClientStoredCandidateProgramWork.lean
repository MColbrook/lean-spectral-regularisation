module

/- Attributed actual stored-vector consumer port of StoredCandidateProgramWork; original
strict source SHA256 a06f8a3862ccbd04c6a39521b1bdc1a9663d842eaafdff8a18fbd6228b30f1d7.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateGeometryWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateCauchyWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientCauchyDenseTailData
variable {q R : ℕ}

def layoutAssignments : List Assignment := [
  .literal 58490 0,.literal 58491 1,.literal 58492 2,
  .add 58400 58000 58001,.add 58400 58400 58002,.add 58400 58400 58491,.mul 58400 58400 58492,
  .mul 58401 58000 58001,.mul 58401 58401 58492,
  .mul 58402 58000 58000,.mul 58402 58402 58492,
  .add 58403 58011 58400,
  .add 58404 58403 58401,.add 58404 58404 58400,
  .add 58405 58404 58401,.add 58405 58405 58400,
  .add 58406 58405 58402,.add 58406 58406 58400,
  .add 58407 58406 58402,.add 58407 58407 58400,
  .add 58408 58407 58402,.add 58408 58408 58400,
  .add 58409 58408 58402,.add 58409 58409 58400,
  .add 3200 58001 58490,.add 3201 58000 58490,
  .add 3202 58006 58490,.add 3203 58403 58490]

def qAssignments : List Assignment := [
  .add 3200 58000 58490,.add 3201 58001 58490,
  .add 3202 58005 58490,.add 3203 58404 58490]

def xAssignments : List Assignment := [
  .add 3200 58000 58490,.add 3201 58000 58490,
  .add 3202 58009 58490,.add 3203 58405 58490]

def rightAssignments : List Assignment := [
  .add 0 58000 58490,.add 1 58001 58490,.add 2 58000 58490,
  .add 15 58004 58490,.add 16 58003 58490,.add 17 58403 58490,
  .add 18 58404 58490,.add 19 58405 58490,.add 20 58406 58490,.add 21 58409 58490]

def rightTransposeAssignments : List Assignment := [
  .add 3200 58000 58490,.add 3201 58000 58490,
  .add 3202 58406 58490,.add 3203 58407 58490]

def leftAssignments : List Assignment := [
  .add 0 58000 58490,.add 1 58002 58490,.add 2 58000 58490,
  .add 15 58004 58490,.add 16 58003 58490,.add 17 58007 58490,
  .add 18 58008 58490,.add 19 58010 58490,.add 20 58408 58490,.add 21 58409 58490]

def returnAssignments : List Assignment := [
  .add 0 58000 58490,.add 1 58001 58490,.add 2 58002 58490,
  .add 15 58407 58490,.add 16 58408 58490,.add 17 58409 58490,
  .add 18 58407 58402,.add 19 58408 58402,.add 20 58403 58490,
  .add 21 58404 58490,.add 22 58405 58490,.add 23 58406 58490]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program layoutAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program qAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program xAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program rightAssignments).length,(wholeProgram K scheme).length,
  (program rightTransposeAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program leftAssignments).length,(wholeProgram K scheme).length,
  (program returnAssignments).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ→Program
  | 0 => call K scheme 0 1 (program layoutAssignments)
  | 1 => call K scheme 1 2 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 2 => call K scheme 2 3 (program qAssignments)
  | 3 => call K scheme 3 4 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 4 => call K scheme 4 5 (program xAssignments)
  | 5 => call K scheme 5 6 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 6 => call K scheme 6 7 (program rightAssignments)
  | 7 => call K scheme 7 8 (wholeProgram K scheme)
  | 8 => call K scheme 8 9 (program rightTransposeAssignments)
  | 9 => call K scheme 9 10 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 10 => call K scheme 10 11 (program leftAssignments)
  | 11 => call K scheme 11 12 (wholeProgram K scheme)
  | 12 => call K scheme 12 13 (program returnAssignments)
  | _ => [.halt]

def candidateProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 14).flatMap (block K scheme)

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 14).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 14).drop (b+1)).flatMap (block K scheme)

def clock (K q R n r s B : ℕ) : ℕ :=
  wholeClock K q R n r n (NLAFFTClientStoredCandidateGeometry.scratchBase n r s B)+
  wholeClock K q R n s n (NLAFFTClientStoredCandidateGeometry.scratchBase n r s B)+
  NLAOrdinaryRectangularTransposeProgram.transposeClock r n+
  NLAOrdinaryRectangularTransposeProgram.transposeClock n r+
  2*NLAOrdinaryRectangularTransposeProgram.transposeClock n n+200

/- The unchanged fourteen-block code is first checked with an abstract
   dense-kernel list. Concrete specialization is opaque theorem use,
   preventing kernel expansion of the large actual FFT source. -/
def kernelBlockLengths (dense : Program) : List ℕ := [
  (program layoutAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program qAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program xAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program rightAssignments).length,dense.length,
  (program rightTransposeAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program leftAssignments).length,dense.length,(program returnAssignments).length,1]
def kernelAddress (dense : Program) (b : ℕ) : ℕ := ((kernelBlockLengths dense).take b).sum
def kernelCall (dense : Program) (b next : ℕ) (p : Program) : Program :=
  p.map (relocateInstruction (kernelAddress dense b) (.copy 0 0 (kernelAddress dense next)))
def kernelBlock (dense : Program) : ℕ→Program
  | 0 => kernelCall dense 0 1 (program layoutAssignments)
  | 1 => kernelCall dense 1 2 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 2 => kernelCall dense 2 3 (program qAssignments)
  | 3 => kernelCall dense 3 4 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 4 => kernelCall dense 4 5 (program xAssignments)
  | 5 => kernelCall dense 5 6 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 6 => kernelCall dense 6 7 (program rightAssignments)
  | 7 => kernelCall dense 7 8 dense
  | 8 => kernelCall dense 8 9 (program rightTransposeAssignments)
  | 9 => kernelCall dense 9 10 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 10 => kernelCall dense 10 11 (program leftAssignments)
  | 11 => kernelCall dense 11 12 dense
  | 12 => kernelCall dense 12 13 (program returnAssignments)
  | _ => [.halt]
def kernelCandidateProgram (dense : Program) : Program := (List.range 14).flatMap (kernelBlock dense)
def kernelBeforeBlocks (dense : Program) (b : ℕ) : Program :=
  ((List.range 14).take b).flatMap (kernelBlock dense)
def kernelAfterBlocks (dense : Program) (b : ℕ) : Program :=
  ((List.range 14).drop (b+1)).flatMap (kernelBlock dense)

theorem kernel_block_length (dense : Program) (b : ℕ) (hb : b<14) :
    (kernelBlock dense b).length=(kernelBlockLengths dense).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (dense : Program) (b : ℕ) (hb : b<14) :
    kernelCandidateProgram dense=kernelBeforeBlocks dense b++kernelBlock dense b++kernelAfterBlocks dense b := by
  interval_cases b <;> simp [kernelCandidateProgram,kernelBeforeBlocks,kernelAfterBlocks,
    List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (dense : Program) (b : ℕ) (hb : b<14) :
    (kernelBeforeBlocks dense b).length=kernelAddress dense b := by
  interval_cases b <;> simp [kernelBeforeBlocks,kernelAddress,List.range_succ,
    kernel_block_length,kernelBlockLengths]

theorem block_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<14) :
    (block K scheme b).length=(blockLengths K scheme).getD b 0 :=
  kernel_block_length (wholeProgram K scheme) b hb

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<14) :
    candidateProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b :=
  kernel_program_split (wholeProgram K scheme) b hb

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<14) :
    (beforeBlocks K scheme b).length=address K scheme b :=
  kernel_beforeBlocks_length (wholeProgram K scheme) b hb

end NLAFFTClientStoredCandidateProgram
