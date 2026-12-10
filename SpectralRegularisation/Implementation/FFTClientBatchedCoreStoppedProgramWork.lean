module

/- Attributed source port of BatchedCoreStoppedProgramWork; original pinned source SHA256 858b894534f77026158deccccc1922820c748cd164f6ba6ca157787b604814ae. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCorePackedLeafCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLowerSourceCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingCoefficientWork
public import SpectralRegularisation.Implementation.NaturalTileCoverWork

@[expose] public section

/-! Forward degree-halving controller. Cross slots advance monotonically,
so the checked cross packer's source-before-output ABI is respected. The
reservation is Nat address arithmetic; no instruction clears an address gap.
Correctness, capacity and the complete clock are proved in separate clients. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def rootAssignments : List Assignment := [
  .literal 26030 0,.literal 26031 1,.literal 26032 2,
  .add 26000 0 26030,.add 26001 1 26030,.add 26002 2 26030,
  .add 26003 3 26030,.add 26004 4 26030,.add 26005 5 26030,
  .add 26006 6 26030,.add 26007 7 26030,.add 26008 8 26030,
  .add 26009 15 26030,.add 26010 16 26030,.add 26011 17 26030,
  .add 26012 18 26030,.add 26013 19 26030,.add 26014 20 26030,
  .literal 26020 0,.add 26021 3 26030,.add 26022 4 26030,
  .add 26023 16 26030,.add 26024 17 26030,.add 26025 7 26030,
  .add 26040 26001 26002,.mul 26041 26040 26004,
  .mul 26042 26041 26032,.add 26043 26004 26032,
  .mul 26044 26043 26042,.add 26045 26013 26044,
  .mul 26050 26001 26004,.mul 26050 26050 26032]

def halfAssignments : List Assignment := [
  .add 1600 26022 26030,.literal 1601 2]

def lowerAssignments : List Assignment := [
  .add 26027 1611 26030,
  .add 0 26021 26030,.add 1 26001 26030,.add 2 26002 26030,
  .add 3 26021 26030,.add 4 26027 26030,.add 5 26005 26030,
  .add 6 26006 26030,.add 7 26025 26030,.literal 8 0,
  .add 15 26009 26030,.add 16 26023 26030,.add 17 26024 26030,
  .add 18 26012 26030,.add 19 26045 26030,.add 20 26014 26030]

def crossAssignments : List Assignment := [
  .add 26046 26020 26031,.mul 26047 26046 26042,
  .add 26048 26013 26047,.add 26049 26048 26050,
  .add 0 26001 26030,.add 1 26002 26030,.add 2 26021 26030,
  .add 3 26027 26030,.add 15 26023 26030,.add 16 26024 26030,
  .add 17 26048 26030,.add 18 26049 26030]

def advanceAssignments : List Assignment := [
  .add 26020 26020 26031,.add 26021 2 26030,.add 26022 3 26030,
  .add 26023 15 26030,.add 26024 16 26030,.add 26025 26025 26027]

def leafAssignments : List Assignment := [
  .add 0 26021 26030,.add 1 26001 26030,.add 2 26002 26030,
  .add 3 26021 26030,.add 4 26022 26030,.add 5 26005 26030,
  .add 6 26006 26030,.add 7 26025 26030,.literal 8 1,
  .add 15 26009 26030,.add 16 26023 26030,.add 17 26024 26030,
  .add 18 26012 26030,.add 19 26045 26030,.add 20 26014 26030]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program rootAssignments).length,2,(program halfAssignments).length,
  NLANaturalTileCover.coverProgram.length,(program lowerAssignments).length,
  (NLAFFTClientBatchedCoreSharedLowerProgram.sharedLowerProgram K scheme).length,
  (program crossAssignments).length,NLAFFTClientBatchedCoreCrossPackingProgram.packingProgram.length,
  (program advanceAssignments).length,(program leafAssignments).length,
  (NLAFFTClientBatchedCorePackedLeafProgram.packedLeafProgram K scheme).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def guard (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program := [
  .indexAdd 26026 26021 26021 (address K scheme 1+1),
  .indexBranchLT 26026 26001 (address K scheme 2) (address K scheme 9)]

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program rootAssignments)
  | 1 => guard K scheme
  | 2 => call K scheme 2 3 (program halfAssignments)
  | 3 => call K scheme 3 4 NLANaturalTileCover.coverProgram
  | 4 => call K scheme 4 5 (program lowerAssignments)
  | 5 => call K scheme 5 6 (NLAFFTClientBatchedCoreSharedLowerProgram.sharedLowerProgram K scheme)
  | 6 => call K scheme 6 7 (program crossAssignments)
  | 7 => call K scheme 7 8 NLAFFTClientBatchedCoreCrossPackingProgram.packingProgram
  | 8 => call K scheme 8 1 (program advanceAssignments)
  | 9 => call K scheme 9 10 (program leafAssignments)
  | 10 => call K scheme 10 11 (NLAFFTClientBatchedCorePackedLeafProgram.packedLeafProgram K scheme)
  | _ => [.halt]

def stoppedProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 12).flatMap (block K scheme)

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 12).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 12).drop (b+1)).flatMap (block K scheme)

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ)
    (s : MachineState) : MachineState :=
  {relocateState (address K scheme b) s with pc:=address K scheme next}

end NLAFFTClientBatchedCoreStoppedProgram
