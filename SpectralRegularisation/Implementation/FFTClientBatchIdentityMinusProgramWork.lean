module

/- Attributed higher-client port of BatchIdentityMinusProgramWork; original guarded source
SHA256 f2a432cf911c0165ca66325099f40a53cbd889e401d26c981a4a2d398dbe3c88. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryRootWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def headerAssignments : List Assignment := [
  .literal 47804 0,.literal 47805 0,.literal 47890 1,.literal 47891 0,
  .literal 47892 2,.mul 47807 47801 47801,.mul 47809 47800 47892,
  .add 47808 47803 47809]

def rowAssignments : List Assignment := [.literal 47805 0]
def columnAssignments : List Assignment := [.add 47805 47805 47890]
def nextRowAssignments : List Assignment := [.add 47804 47804 47890]

def gatherAssignments : List Assignment := [
  .mul 47806 47804 47801,.add 47806 47806 47805,
  .mul 47810 47806 47892,.add 47811 47802 47810,
  .add 0 47800 47891,.add 1 47890 47891,.add 2 47807 47891,
  .add 3 47890 47891,.add 15 47811 47891,.add 16 47803 47891]

def writerAssignments : List Assignment := [
  .add 43000 47800 47891,.add 43001 47801 47891,
  .add 43002 47804 47891,.add 43003 47805 47891,
  .add 43004 47803 47891,.add 43005 47802 47891]

def returnAssignments : List Assignment := [
  .add 0 47800 47891,.add 1 47801 47891,.add 15 47802 47891,
  .add 16 47803 47891,.add 17 47808 47891,.add 18 47808 47891]

def blockLengths : List ℕ := [
  (program headerAssignments).length,1,(program rowAssignments).length,1,
  (program gatherAssignments).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program writerAssignments).length,NLAReferenceCauchyPencilEntry.entryProgram.length,
  (program columnAssignments).length,(program nextRowAssignments).length,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ:=(blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ→Program
  | 0 => call 0 1 (program headerAssignments)
  | 1 => [.indexBranchLT 47804 47801 (address 2) (address 10)]
  | 2 => call 2 3 (program rowAssignments)
  | 3 => [.indexBranchLT 47805 47801 (address 4) (address 9)]
  | 4 => call 4 5 (program gatherAssignments)
  | 5 => call 5 6 NLAStridedRowCopyProgram.rowCopyProgram
  | 6 => call 6 7 (program writerAssignments)
  | 7 => call 7 8 NLAReferenceCauchyPencilEntry.entryProgram
  | 8 => call 8 3 (program columnAssignments)
  | 9 => call 9 1 (program nextRowAssignments)
  | 10 => call 10 11 (program returnAssignments)
  | _ => [.halt]

def batchProgram : Program:=(List.range 12).flatMap block
def beforeBlocks (b : ℕ) : Program:=((List.range 12).take b).flatMap block
def afterBlocks (b : ℕ) : Program:=((List.range 12).drop (b+1)).flatMap block
def clock (N k : ℕ) : ℕ:=17+k*(k*(47*N+58)+6)

theorem block_length (b : ℕ) (hb : b < 12) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (b : ℕ) (hb : b < 12) :
    batchProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [batchProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 12) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem clock_bound (N k : ℕ) : clock N k≤100*(N+1)*(k+1)^2 := by
  unfold clock
  nlinarith [Nat.zero_le (N*k*k),Nat.zero_le (N*k),Nat.zero_le (k*k)]

end NLAFFTClientBatchIdentityMinusProgram
