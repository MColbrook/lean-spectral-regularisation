module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryProgramWork; original source SHA256
7c0dc43a93a72232aa3f7038e3fb5bb7de804ae00279cf6b64b11bcf2e73083e. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryLayoutWork
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryRootWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryRootWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

/-! Author controller for ONE ordinary reference-coordinate Cauchy entry.
Inputs43600=n,43601=k,43602=row,43603=column,43604=lambda source,
43605=left k-by-n table,43606=right n-by-k table,43607=stable matrix base.
All original source arrays end before43607. No extracted vectors/evaluated
values/table reservation oracle is an input. The compile-time radix is fixed
before these words. Whole execution/frame/clock proofs remain pending.

Two sparse I-S calls with a strided gather between implement an ordinary S
scatter: delta-(delta-S)=S. The gather reuses the now-dead scalar scratch,
whose first N words fit in the derived old scalar end. No sparse-frame claim
is taken from the old strided copy theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 43630 0,.literal 43631 1,.literal 43632 2,
  .add 43608 44000 43630,
  .mul 43614 43601 43601,
  .add 43616 43608 43631,.mul 43616 43616 43614,.mul 43616 43616 43632,
  .add 43617 43607 43616,
  .mul 43618 43608 43632,.add 43619 43617 43618,
  .add 43609 43619 43618,.mul 43620 43601 43632,.add 43609 43609 43620,
  .mul 43621 43600 43632,.add 43610 43609 43621,.add 43611 43610 43621,
  .mul 43612 43602 43601,.add 43612 43612 43603,
  .mul 43613 43612 43632,.add 43613 43607 43613]

def leftAssignments : List Assignment := [
  .literal 0 1,.add 1 43600 43630,.add 2 43600 43630,.add 3 43600 43630,
  .mul 43622 43602 43600,.mul 43622 43622 43632,.add 15 43605 43622,
  .add 16 43609 43630]

def rightAssignments : List Assignment := [
  .add 0 43600 43630,.literal 1 1,.add 2 43601 43630,.literal 3 1,
  .mul 43622 43603 43632,.add 15 43606 43622,.add 16 43610 43630]

def scalarAssignments : List Assignment := [
  .add 42100 43600 43630,.add 42101 43604 43630,
  .add 42102 43609 43630,.add 42103 43610 43630,.add 42104 43611 43630,
  .add 42105 43608 43630,.add 42106 44001 43630]

def firstScatterAssignments : List Assignment := [
  .add 43000 43608 43630,.add 43001 43601 43630,
  .add 43002 43602 43630,.add 43003 43603 43630,
  .add 43004 16 43630,.add 43005 43607 43630]

def gatherAssignments : List Assignment := [
  .add 0 43608 43630,.literal 1 1,.add 2 43614 43630,.literal 3 1,
  .add 15 43613 43630,.add 16 43611 43630]

def secondScatterAssignments : List Assignment := [
  .add 43000 43608 43630,.add 43001 43601 43630,
  .add 43002 43602 43630,.add 43003 43603 43630,
  .add 43004 43611 43630,.add 43005 43607 43630]

def blockLengths (radix : ℕ) : List ℕ := [
  (program setupAssignments).length,(program leftAssignments).length,
  NLAStridedRowCopyProgram.rowCopyProgram.length,(program rightAssignments).length,
  NLAStridedRowCopyProgram.rowCopyProgram.length,(program scalarAssignments).length,
  (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix).length,
  (program firstScatterAssignments).length,NLAReferenceCauchyPencilEntry.entryProgram.length,
  (program gatherAssignments).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program secondScatterAssignments).length,NLAReferenceCauchyPencilEntry.entryProgram.length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program setupAssignments)
  | 1 => call radix 1 2 (program leftAssignments)
  | 2 => call radix 2 3 NLAStridedRowCopyProgram.rowCopyProgram
  | 3 => call radix 3 4 (program rightAssignments)
  | 4 => call radix 4 5 NLAStridedRowCopyProgram.rowCopyProgram
  | 5 => call radix 5 6 (program scalarAssignments)
  | 6 => call radix 6 7 (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix)
  | 7 => call radix 7 8 (program firstScatterAssignments)
  | 8 => call radix 8 9 NLAReferenceCauchyPencilEntry.entryProgram
  | 9 => call radix 9 10 (program gatherAssignments)
  | 10 => call radix 10 11 NLAStridedRowCopyProgram.rowCopyProgram
  | 11 => call radix 11 12 (program secondScatterAssignments)
  | 12 => call radix 12 13 NLAReferenceCauchyPencilEntry.entryProgram
  | _ => [.halt]

def scalarEntryProgram (radix : ℕ) : Program := (List.range 14).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 14).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 14).drop (b+1)).flatMap (block radix)

/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : List ℕ := [
  (program setupAssignments).length,(program leftAssignments).length,
  abstractKernel2.length,(program rightAssignments).length,
  abstractKernel2.length,(program scalarAssignments).length,
  (abstractKernel0).length,
  (program firstScatterAssignments).length,abstractKernel1.length,
  (program gatherAssignments).length,abstractKernel2.length,
  (program secondScatterAssignments).length,abstractKernel1.length,1]

def kernelAddress (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : ℕ := ((kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b) (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 0 1 (program setupAssignments)
  | 1 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 1 2 (program leftAssignments)
  | 2 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 2 3 abstractKernel2
  | 3 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 3 4 (program rightAssignments)
  | 4 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 4 5 abstractKernel2
  | 5 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 5 6 (program scalarAssignments)
  | 6 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 6 7 (abstractKernel0)
  | 7 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 7 8 (program firstScatterAssignments)
  | 8 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 8 9 abstractKernel1
  | 9 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 9 10 (program gatherAssignments)
  | 10 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 10 11 abstractKernel2
  | 11 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 11 12 (program secondScatterAssignments)
  | 12 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 12 13 abstractKernel1
  | _ => [.halt]

def kernelScalarEntryProgram (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : Program := (List.range 14).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program := ((List.range 14).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program := ((List.range 14).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<14) : (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<14) :
    kernelScalarEntryProgram abstractKernel0 abstractKernel1 abstractKernel2 radix=kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelScalarEntryProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<14) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (radix b : ℕ) (hb : b<14) : (block radix b).length=(blockLengths radix).getD b 0 :=
  kernel_block_length (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAReferenceCauchyPencilEntry.entryProgram) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb

theorem program_split (radix b : ℕ) (hb : b<14) :
    scalarEntryProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b :=
  kernel_program_split (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAReferenceCauchyPencilEntry.entryProgram) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb

theorem beforeBlocks_length (radix b : ℕ) (hb : b<14) :
    (beforeBlocks radix b).length=address radix b :=
  kernel_beforeBlocks_length (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAReferenceCauchyPencilEntry.entryProgram) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb


end NLAFFTClientReferenceCauchyQueryScalarEntry
