module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorProgramWork; original source SHA256
4e2e0c7e069c2367d2e354a1a7f256a01e2a5d0884340d0dbfa197b9c6ebd818. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorGeometryWork
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallCallerWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchCallerWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 56590 0,.add 56500 47600 56590,.add 56501 47601 56590,
  .add 56502 47608 56590,.add 56503 47609 56590,.add 56504 47610 56590,
  .add 56505 47602 56590,.add 56506 47603 56590,.add 56507 47604 56590,
  .add 56508 47605 56590,.add 56509 47606 56590]

def cofactorAssignments : List Assignment := [
  .add 56510 15 56590,.add 56511 17 56590,.add 56512 16 56590,
  .add 56000 56501 56590,.add 56001 56503 56590,
  .add 56002 15 56590,.add 56003 17 56590]

def transposeAssignments (onLeft : Bool) : List Assignment :=
  if onLeft then [
    .add 56513 17 56590,.add 56514 17 56590,
    .add 3200 56503 56590,.add 3201 56501 56590,
    .add 3202 56511 56590,.add 3203 17 56590]
  else [.add 56513 17 56590,.add 56514 56511 56590]

def returnAssignments (onLeft : Bool) : List Assignment := [
  .add 0 (if onLeft then 56501 else 56503) 56590,
  .add 1 (if onLeft then 56503 else 56501) 56590,.add 15 56514 56590,
  .add 16 (if onLeft then 17 else 16) 56590,.add 18 17 56590,.add 19 56509 56590]

def blockLengths (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (program cacheAssignments).length,
  (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix).length,
  (program cofactorAssignments).length,
  (NLASelectedCofactorBatchProgram.batchProgram onLeft).length,
  (program (transposeAssignments onLeft)).length,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program (returnAssignments onLeft)).length,1]

def address (onLeft : Bool) (radix b : ℕ) : ℕ := ((blockLengths onLeft radix).take b).sum

def call (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address onLeft radix b) (.copy 0 0 (address onLeft radix next)))

def block (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => call onLeft radix 0 1 (program cacheAssignments)
  | 1 => call onLeft radix 1 2 (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix)
  | 2 => call onLeft radix 2 3 (program cofactorAssignments)
  | 3 => call onLeft radix 3 4 (NLASelectedCofactorBatchProgram.batchProgram onLeft)
  | 4 => call onLeft radix 4 (if onLeft then 5 else 6) (program (transposeAssignments onLeft))
  | 5 => call onLeft radix 5 6 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 6 => call onLeft radix 6 7 (program (returnAssignments onLeft))
  | _ => [.halt]

def cofactorProgram (onLeft : Bool) (radix : ℕ) : Program := (List.range 8).flatMap (block onLeft radix)

def beforeBlocks (onLeft : Bool) (radix b : ℕ) : Program := ((List.range 8).take b).flatMap (block onLeft radix)

def afterBlocks (onLeft : Bool) (radix b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (block onLeft radix)

def clock (onLeft : Bool) (radix n k p count queries : ℕ) : ℕ :=
  NLAFFTClientResolventQuerySmallProgram.clock onLeft radix n k p count queries+
    NLASelectedCofactorBatchProgram.clock count k+
    (if onLeft then NLAOrdinaryRectangularTransposeProgram.transposeClock count k else 0)+50


/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix : ℕ) : List ℕ := [
  (program cacheAssignments).length,
  (abstractKernel0).length,
  (program cofactorAssignments).length,
  (abstractKernel2).length,
  (program (transposeAssignments onLeft)).length,
  abstractKernel1.length,
  (program (returnAssignments onLeft)).length,1]

def kernelAddress (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) : ℕ := ((kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b) (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 0 1 (program cacheAssignments)
  | 1 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 1 2 (abstractKernel0)
  | 2 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 2 3 (program cofactorAssignments)
  | 3 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 3 4 (abstractKernel2)
  | 4 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 4 (if onLeft then 5 else 6) (program (transposeAssignments onLeft))
  | 5 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 5 6 abstractKernel1
  | 6 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix 6 7 (program (returnAssignments onLeft))
  | _ => [.halt]

def kernelCofactorProgram (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix : ℕ) : Program := (List.range 8).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) : Program := ((List.range 8).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix).getD b 0 := by
  interval_cases b <;> cases onLeft <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    kernelCofactorProgram abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix=kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b++kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b := by
  interval_cases b <;>
    simp [kernelCofactorProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b).length=kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 onLeft radix b := by
  interval_cases b <;>
    simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    (block onLeft radix b).length=(blockLengths onLeft radix).getD b 0 :=
  kernel_block_length (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix) (NLAOrdinaryRectangularTransposeProgram.transposeProgram) (NLASelectedCofactorBatchProgram.batchProgram onLeft) onLeft radix b hb

theorem program_split (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    cofactorProgram onLeft radix=beforeBlocks onLeft radix b++block onLeft radix b++afterBlocks onLeft radix b :=
  kernel_program_split (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix) (NLAOrdinaryRectangularTransposeProgram.transposeProgram) (NLASelectedCofactorBatchProgram.batchProgram onLeft) onLeft radix b hb

theorem beforeBlocks_length (onLeft : Bool) (radix b : ℕ) (hb : b<8) :
    (beforeBlocks onLeft radix b).length=address onLeft radix b :=
  kernel_beforeBlocks_length (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix) (NLAOrdinaryRectangularTransposeProgram.transposeProgram) (NLASelectedCofactorBatchProgram.batchProgram onLeft) onLeft radix b hb


end NLAFFTClientResolventQueryCofactorProgram
