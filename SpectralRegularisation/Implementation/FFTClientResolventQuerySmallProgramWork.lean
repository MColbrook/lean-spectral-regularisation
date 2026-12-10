module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQuerySmallProgramWork; original source SHA256
ddc7bcdd3140d04e4d0083a8bdafd6b3d7c374e5f574880ecf92cb1f0a10d09a. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductRootWork
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQuerySmallProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def batchAssignments : List Assignment := [
  .literal 48190 0,.add 48100 16 48190,
  .add 47800 0 48190,.add 47801 1 48190,
  .add 47802 15 48190,.add 47803 17 48190]

def returnAssignments : List Assignment := [.add 16 48100 48190]

def blockLengths (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix).length,
  (program batchAssignments).length,NLAFFTClientBatchIdentityMinusProgram.batchProgram.length,
  (program returnAssignments).length,1]

def address (onLeft : Bool) (radix b : ℕ) : ℕ:=((blockLengths onLeft radix).take b).sum

def call (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address onLeft radix b) (.copy 0 0 (address onLeft radix next)))

def block (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => call onLeft radix 0 1 (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix)
  | 1 => call onLeft radix 1 2 (program batchAssignments)
  | 2 => call onLeft radix 2 3 NLAFFTClientBatchIdentityMinusProgram.batchProgram
  | 3 => call onLeft radix 3 4 (program returnAssignments)
  | _ => [.halt]

def matrixProgram (onLeft : Bool) (radix : ℕ) : Program:=(List.range 5).flatMap (block onLeft radix)

def beforeBlocks (onLeft : Bool) (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (block onLeft radix)
def afterBlocks (onLeft : Bool) (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (block onLeft radix)

def clock (onLeft : Bool) (radix n k p count queries : ℕ) : ℕ :=
  NLAFFTClientResolventQueryProductProgram.clock onLeft radix n k p count queries+
    NLAFFTClientBatchIdentityMinusProgram.clock count k+11

/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (abstractKernel0).length,
  (program batchAssignments).length,abstractKernel1.length,
  (program returnAssignments).length,1]

def kernelAddress (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : ℕ:=((kernelBlockLengths abstractKernel0 abstractKernel1 onLeft radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 onLeft radix b) (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 onLeft radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 0 1 (abstractKernel0)
  | 1 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 1 2 (program batchAssignments)
  | 2 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 2 3 abstractKernel1
  | 3 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 3 4 (program returnAssignments)
  | _ => [.halt]

def kernelMatrixProgram (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : Program:=(List.range 5).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    (kernelBlock abstractKernel0 abstractKernel1 onLeft radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 onLeft radix).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    kernelMatrixProgram abstractKernel0 abstractKernel1 onLeft radix=kernelBeforeBlocks abstractKernel0 abstractKernel1 onLeft radix b++kernelBlock abstractKernel0 abstractKernel1 onLeft radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 onLeft radix b := by
  interval_cases b <;>
    simp [kernelMatrixProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 onLeft radix b).length=kernelAddress abstractKernel0 abstractKernel1 onLeft radix b := by
  interval_cases b <;>
    simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    (block onLeft radix b).length=(blockLengths onLeft radix).getD b 0 :=
  kernel_block_length (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix) (NLAFFTClientBatchIdentityMinusProgram.batchProgram) onLeft radix b hb

theorem program_split (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    matrixProgram onLeft radix=beforeBlocks onLeft radix b++block onLeft radix b++afterBlocks onLeft radix b :=
  kernel_program_split (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix) (NLAFFTClientBatchIdentityMinusProgram.batchProgram) onLeft radix b hb

theorem beforeBlocks_length (onLeft : Bool) (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks onLeft radix b).length=address onLeft radix b :=
  kernel_beforeBlocks_length (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix) (NLAFFTClientBatchIdentityMinusProgram.batchProgram) onLeft radix b hb


end NLAFFTClientResolventQuerySmallProgram
