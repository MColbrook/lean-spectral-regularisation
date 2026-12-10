module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductProgramWork; original source SHA256
163c367fa313819324d79f8a176bc45a2132b16a212223325801796bb36af4c1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.GeneralRectangularProductProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def productRows (onLeft : Bool) (n k : ℕ) : ℕ := if onLeft then k else n
def productCols (onLeft : Bool) (n k : ℕ) : ℕ := if onLeft then n else k

def productAssignments (onLeft : Bool) : List Assignment := [
  .literal 47690 0,
  .add 47014 (if onLeft then 47601 else 47600) 47690,
  .add 47000 47608 47690,
  .add 47001 (if onLeft then 47600 else 47601) 47690,
  .add 47002 47603 47690,.add 47003 47604 47690,.add 47004 47606 47690]

def tableAssignments (onLeft : Bool) : List Assignment := [
  .add 43600 47600 47690,.add 43601 47601 47690,.add 43604 47602 47690,
  .add 43605 (if onLeft then 47606 else 47605) 47690,
  .add 43606 (if onLeft then 47605 else 47606) 47690,
  .add 43607 16 47690,.add 47607 16 47690,
  .add 44000 47609 47690,.add 44001 47610 47690]

def blockLengths (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (program (productAssignments onLeft)).length,
  NLAGeneralRectangularProductProgram.matrixProgram.length,
  (program (tableAssignments onLeft)).length,
  (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix).length,1]

def address (onLeft : Bool) (radix b : ℕ) : ℕ :=
  ((blockLengths onLeft radix).take b).sum

def call (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address onLeft radix b)
    (.copy 0 0 (address onLeft radix next)))

def block (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => call onLeft radix 0 1 (program (productAssignments onLeft))
  | 1 => call onLeft radix 1 2 NLAGeneralRectangularProductProgram.matrixProgram
  | 2 => call onLeft radix 2 3 (program (tableAssignments onLeft))
  | 3 => call onLeft radix 3 4 (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix)
  | _ => [.halt]

def productTableProgram (onLeft : Bool) (radix : ℕ) : Program :=
  (List.range 5).flatMap (block onLeft radix)
def beforeBlocks (onLeft : Bool) (radix b : ℕ) : Program :=
  ((List.range 5).take b).flatMap (block onLeft radix)
def afterBlocks (onLeft : Bool) (radix b : ℕ) : Program :=
  ((List.range 5).drop (b+1)).flatMap (block onLeft radix)

def clock (onLeft : Bool) (radix n k p count queries : ℕ) : ℕ :=
  NLAGeneralRectangularProductProgram.clock (productRows onLeft n k)
    (productCols onLeft n k) p+
    NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n k count queries+20

theorem product_size (onLeft : Bool) (n k : ℕ) :
    productRows onLeft n k*productCols onLeft n k=k*n := by
  cases onLeft <;> simp [productRows,productCols,Nat.mul_comm]

/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (program (productAssignments onLeft)).length,
  abstractKernel1.length,
  (program (tableAssignments onLeft)).length,
  (abstractKernel0).length,1]

def kernelAddress (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : ℕ :=
  ((kernelBlockLengths abstractKernel0 abstractKernel1 onLeft radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 onLeft radix b)
    (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 onLeft radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 0 1 (program (productAssignments onLeft))
  | 1 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 1 2 abstractKernel1
  | 2 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 2 3 (program (tableAssignments onLeft))
  | 3 => kernelCall abstractKernel0 abstractKernel1 onLeft radix 3 4 (abstractKernel0)
  | _ => [.halt]

def kernelProductTableProgram (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix : ℕ) : Program :=
  (List.range 5).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : Program :=
  ((List.range 5).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) : Program :=
  ((List.range 5).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 onLeft radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    (kernelBlock abstractKernel0 abstractKernel1 onLeft radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 onLeft radix).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    kernelProductTableProgram abstractKernel0 abstractKernel1 onLeft radix=
      kernelBeforeBlocks abstractKernel0 abstractKernel1 onLeft radix b++kernelBlock abstractKernel0 abstractKernel1 onLeft radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 onLeft radix b := by
  interval_cases b <;>
    simp [kernelProductTableProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 onLeft radix b).length=kernelAddress abstractKernel0 abstractKernel1 onLeft radix b := by
  interval_cases b <;>
    simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    (block onLeft radix b).length=(blockLengths onLeft radix).getD b 0 :=
  kernel_block_length (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix) (NLAGeneralRectangularProductProgram.matrixProgram) onLeft radix b hb

theorem program_split (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    productTableProgram onLeft radix=
      beforeBlocks onLeft radix b++block onLeft radix b++afterBlocks onLeft radix b :=
  kernel_program_split (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix) (NLAGeneralRectangularProductProgram.matrixProgram) onLeft radix b hb

theorem beforeBlocks_length (onLeft : Bool) (radix b : ℕ) (hb : b<5) :
    (beforeBlocks onLeft radix b).length=address onLeft radix b :=
  kernel_beforeBlocks_length (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix) (NLAGeneralRectangularProductProgram.matrixProgram) onLeft radix b hb


end NLAFFTClientResolventQueryProductProgram
