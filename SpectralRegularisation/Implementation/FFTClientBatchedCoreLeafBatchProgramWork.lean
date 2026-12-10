module

/- Attributed source port of BatchedCoreLeafBatchProgramWork; original pinned source SHA256 d73662b75efd6cd83a8cb08fcb76810d11550e5925a68c398893b89a925138f4. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductProgramWork

@[expose] public section

/- A leaf RHS batch computes its clipped width and ordinary shifted source
and accumulator pointers before calling the unchanged two-product code.
Root metadata is above every register written by that code. -/
noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def rootAssignments : List Assignment := [
  .add 24000 0 24030,.add 24001 1 24030,.add 24002 2 24030,.add 24003 3 24030,
  .add 24004 4 24030,.add 24005 5 24030,.add 24006 6 24030,.add 24007 7 24030,
  .add 24008 8 24030,.add 24009 15 24030,.add 24010 16 24030,.add 24011 17 24030,
  .add 24012 18 24030,.add 24013 19 24030,.add 24014 20 24030]

def initializeAssignments : List Assignment :=
  [.literal 24030 0,.literal 24031 1,.literal 24032 2]++rootAssignments++[.literal 24100 0]

def clipAssignments : List Assignment := [.sub 24102 24002 24100]
def shortAssignments : List Assignment := [.add 24101 24102 24030]
def fullAssignments : List Assignment := [.add 24101 24000 24030]

def layoutAssignments : List Assignment := [
  .mul 24110 24100 24003,.mul 24111 24032 24004,.mul 24112 24110 24111,
  .mul 24113 24032 24112,.add 24114 24011 24113,
  .mul 24115 24100 24006,.mul 24116 24032 24115,.add 24117 24012 24116]

def inputAssignments : List Assignment := [
  .add 0 24000 24030,.add 1 24001 24030,.add 2 24101 24030,.add 3 24003 24030,
  .add 4 24004 24030,.add 5 24005 24030,.add 6 24006 24030,.add 7 24007 24030,
  .add 8 24031 24030,.add 15 24009 24030,.add 16 24010 24030,.add 17 24114 24030,
  .add 18 24117 24030,.add 19 24013 24030,.add 20 24014 24030]

def advanceAssignments : List Assignment := [.add 24100 24100 24101]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program clipAssignments).length,1,(program shortAssignments).length,(program fullAssignments).length,
  (program layoutAssignments).length,(program inputAssignments).length,
  (NLAFFTClientBatchedCoreTwoProductProgram.twoProductProgram K scheme).length,
  (program advanceAssignments).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program clipAssignments)
  | 1 => [.indexBranchLT 24102 24000 (address K scheme 2) (address K scheme 3)]
  | 2 => call K scheme 2 4 (program shortAssignments)
  | 3 => call K scheme 3 4 (program fullAssignments)
  | 4 => call K scheme 4 5 (program layoutAssignments)
  | 5 => call K scheme 5 6 (program inputAssignments)
  | 6 => call K scheme 6 7 (NLAFFTClientBatchedCoreTwoProductProgram.twoProductProgram K scheme)
  | 7 => call K scheme 7 8 (program advanceAssignments)
  | _ => [.halt]

def leafBatchProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 9).flatMap (block K scheme)

theorem leafBatchProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (leafBatchProgram K scheme).length=
      (NLAFFTClientBatchedCoreTwoProductProgram.twoProductProgram K scheme).length+35 := by
  simp [leafBatchProgram,List.range_succ,block,call,program_length,
    clipAssignments,shortAssignments,fullAssignments,layoutAssignments,inputAssignments,advanceAssignments,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientBatchedCoreLeafBatchProgram
