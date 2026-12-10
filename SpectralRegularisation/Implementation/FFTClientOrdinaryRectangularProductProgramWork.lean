module

/- Attributed higher-client port of OrdinaryRectangularProductProgramWork; original guarded
source SHA256 51088d87fefb1a0cb1751aad054876eebdebd2f89488ef801644c5dafa3f111d. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.OrdinaryComplexDotProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def headerAssignments : List Assignment := [
  .literal 47005 0,.literal 47006 0,.literal 47100 1,
  .literal 47101 0,.literal 47102 2,
  .add 47007 47002 47101,.add 47009 47004 47101,
  .mul 47010 47000 47102,.mul 47011 47000 47001,
  .mul 47012 47011 47102,.add 47013 47004 47012]

def rowAssignments : List Assignment := [
  .literal 47006 0,.add 47008 47003 47101]

def dotAssignments : List Assignment := [
  .add 0 47000 47101,.add 1 47001 47101,
  .add 15 47007 47101,.add 16 47008 47101,.add 17 47009 47101]

def columnAssignments : List Assignment := [
  .add 47006 47006 47100,.add 47008 47008 47102,.add 47009 47009 47102]

def nextRowAssignments : List Assignment := [
  .add 47005 47005 47100,.add 47007 47007 47010]

def returnAssignments : List Assignment := [
  .add 0 47000 47101,.add 1 47001 47101,.add 15 47004 47101,
  .add 16 47013 47101,.add 17 47013 47101]

def blockLengths : List ℕ := [
  (program headerAssignments).length,1,(program rowAssignments).length,1,
  (program dotAssignments).length,NLAOrdinaryComplexDotProgram.dotProgram.length,
  (program columnAssignments).length,(program nextRowAssignments).length,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ:=(blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ→Program
  | 0 => call 0 1 (program headerAssignments)
  | 1 => [.indexBranchLT 47005 47000 (address 2) (address 8)]
  | 2 => call 2 3 (program rowAssignments)
  | 3 => [.indexBranchLT 47006 47001 (address 4) (address 7)]
  | 4 => call 4 5 (program dotAssignments)
  | 5 => call 5 6 NLAOrdinaryComplexDotProgram.dotProgram
  | 6 => call 6 3 (program columnAssignments)
  | 7 => call 7 1 (program nextRowAssignments)
  | 8 => call 8 9 (program returnAssignments)
  | _ => [.halt]

def matrixProgram : Program:=(List.range 10).flatMap block
def beforeBlocks (b : ℕ) : Program:=((List.range 10).take b).flatMap block
def afterBlocks (b : ℕ) : Program:=((List.range 10).drop (b+1)).flatMap block
def clock (n k : ℕ) : ℕ:=19+k*(n*(18*k+24)+8)

theorem block_length (b : ℕ) (hb : b<10) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (b : ℕ) (hb : b<10) :
    matrixProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [matrixProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<10) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem clock_schoolbook (n k : ℕ) : clock n k≤50*(n+1)*(k+1)^2 := by
  unfold clock
  nlinarith [Nat.zero_le n,Nat.zero_le (n*k),
    Nat.zero_le (n*k*k),Nat.zero_le (k*k)]

end NLAFFTClientOrdinaryRectangularProductProgram
