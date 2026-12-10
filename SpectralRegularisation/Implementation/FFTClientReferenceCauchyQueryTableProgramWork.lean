module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableProgramWork; original source SHA256
619b1b8e9a98fe024c68739d383d05f155c0de2766e5bbbae18dea5f84561ed6. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryCallerWork

@[expose] public section

/-! Author source: one physical P0 preparation followed by a nested ordinary row/column
loop. The P0 prefix uses the actual lambda array also as two harmless scalar weights; its
numerator values are discarded, and its true P0 evaluations are copied into the stable lower
vector before the k-squared entry calls. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def headerAssignments : List Assignment :=
  [.literal 43602 0,.literal 43603 0,.literal 43800 1,.literal 43801 0]++
    NLAFFTClientReferenceCauchyQueryScalarEntry.setupAssignments

def denominatorAssignments : List Assignment := [
  .add 42100 43600 43801,.add 42101 43604 43801,
  .add 42102 43604 43801,.add 42103 43604 43801,.add 42104 43611 43801,
  .add 42105 43608 43801,.add 42106 44001 43801]

def copyAssignments : List Assignment := [
  .literal 0 1,.add 1 43608 43801,.add 2 43608 43801,.add 3 43608 43801,
  .add 15 42319 43801,.add 16 43617 43801]

def rowAssignments : List Assignment := [.add 43602 43602 43800,.literal 43603 0]

def returnAssignments : List Assignment := [
  .add 0 43608 43801,.add 1 43601 43801,.add 15 43607 43801,
  .add 16 43619 43801,.add 18 17 43801]

def blockLengths (radix : ℕ) : List ℕ := [
  (program headerAssignments).length,(program denominatorAssignments).length,
  (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix).length,(program copyAssignments).length,
  NLAStridedRowCopyProgram.rowCopyProgram.length,1,1,
  (NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram radix).length,1,
  (program rowAssignments).length,(program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program headerAssignments)
  | 1 => call radix 1 2 (program denominatorAssignments)
  | 2 => call radix 2 3 (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix)
  | 3 => call radix 3 4 (program copyAssignments)
  | 4 => call radix 4 5 NLAStridedRowCopyProgram.rowCopyProgram
  | 5 => [.indexBranchLT 43602 43601 (address radix 6) (address radix 10)]
  | 6 => [.indexBranchLT 43603 43601 (address radix 7) (address radix 9)]
  | 7 => call radix 7 8 (NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram radix)
  | 8 => [.indexAdd 43603 43603 43800 (address radix 6)]
  | 9 => call radix 9 5 (program rowAssignments)
  | 10 => call radix 10 11 (program returnAssignments)
  | _ => [.halt]

def tableProgram (radix : ℕ) : Program:=(List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program:=((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 12).drop (b+1)).flatMap (block radix)

def clock (radix n k r queries : ℕ) : ℕ :=
  NLAFFTClientScalarCauchyQueryRoot.clock radix n r+12*(r)+91+
    k*(k*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n r+3)+5)

/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : List ℕ := [
  (program headerAssignments).length,(program denominatorAssignments).length,
  (abstractKernel1).length,(program copyAssignments).length,
  abstractKernel2.length,1,1,
  (abstractKernel0).length,1,
  (program rowAssignments).length,(program returnAssignments).length,1]

def kernelAddress (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : ℕ:=((kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b) (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 0 1 (program headerAssignments)
  | 1 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 1 2 (program denominatorAssignments)
  | 2 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 2 3 (abstractKernel1)
  | 3 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 3 4 (program copyAssignments)
  | 4 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 4 5 abstractKernel2
  | 5 => [.indexBranchLT 43602 43601 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix 6) (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix 10)]
  | 6 => [.indexBranchLT 43603 43601 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix 7) (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix 9)]
  | 7 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 7 8 (abstractKernel0)
  | 8 => [.indexAdd 43603 43603 43800 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix 6)]
  | 9 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 9 5 (program rowAssignments)
  | 10 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 10 11 (program returnAssignments)
  | _ => [.halt]

def kernelTableProgram (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : Program:=(List.range 12).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program:=((List.range 12).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program:=((List.range 12).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<12) :
    (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<12) :
    kernelTableProgram abstractKernel0 abstractKernel1 abstractKernel2 radix=kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelTableProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<12) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (radix b : ℕ) (hb : b<12) :
    (block radix b).length=(blockLengths radix).getD b 0 :=
  kernel_block_length (NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram radix) (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb

theorem program_split (radix b : ℕ) (hb : b<12) :
    tableProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b :=
  kernel_program_split (NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram radix) (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb

theorem beforeBlocks_length (radix b : ℕ) (hb : b<12) :
    (beforeBlocks radix b).length=address radix b :=
  kernel_beforeBlocks_length (NLAFFTClientReferenceCauchyQueryScalarEntry.scalarEntryProgram radix) (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (NLAStridedRowCopyProgram.rowCopyProgram) radix b hb


end NLAFFTClientReferenceCauchyQueryTableProgram
