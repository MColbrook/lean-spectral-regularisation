module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairProgramWork; original source SHA256
3e811b50178ec384ac2566842785793caaf7e3fd4afe3a5c792fe5ccde7e059c. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairGeometryWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def adjointAssignments : List Assignment := [
  .literal 57590 0,.literal 57592 2,.literal 57594 4,
  .mul 57500 57100 57102,.mul 57500 57500 57592,
  .add 57501 57106 57109,.add 57501 57501 57500,
  .add 57502 57100 57102,.mul 57502 57502 57502,.mul 57502 57502 57594,
  .add 57503 57501 57502,
  .add 1500 57100 57590,.add 1501 57102 57590,
  .add 1502 57106 57590,.add 1503 57109 57590]

def rightAssignments : List Assignment := [
  .add 47600 57100 57590,.add 47601 57101 57590,.add 47602 57103 57590,
  .add 47603 57105 57590,.add 47604 57109 57590,.add 47605 57104 57590,
  .add 47606 57503 57590,.add 47608 57102 57590,
  .add 47609 57108 57590,.add 47610 57107 57590]

def leftAssignments : List Assignment := [
  .add 57504 15 57590,.add 57505 16 57590,.add 57506 17 57590,
  .add 47600 57100 57590,.add 47601 57102 57590,.add 47602 57103 57590,
  .add 47603 57104 57590,.add 47604 57105 57590,.add 47605 57109 57590,
  .add 47606 17 57590,.add 47608 57101 57590,
  .add 47609 57108 57590,.add 47610 57107 57590]

def returnAssignments : List Assignment := [
  .add 57507 15 57590,.add 57508 16 57590,.add 57509 17 57590,
  .add 0 57100 57590,.add 1 57108 57590,.add 2 57101 57590,.add 3 57102 57590,
  .add 15 57504 57590,.add 16 57507 57590,.add 18 17 57590,.add 19 57109 57590,
  .add 20 57505 57590,.add 21 57508 57590,.add 22 57506 57590,.add 23 57503 57590]

def blockLengths (radix : ℕ) : List ℕ := [
  (program adjointAssignments).length,NLARectangularConjugateTranspose.transposeProgram.length,
  (program rightAssignments).length,(NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix).length,
  (program leftAssignments).length,(NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix).length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program adjointAssignments)
  | 1 => call radix 1 2 NLARectangularConjugateTranspose.transposeProgram
  | 2 => call radix 2 3 (program rightAssignments)
  | 3 => call radix 3 4 (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix)
  | 4 => call radix 4 5 (program leftAssignments)
  | 5 => call radix 5 6 (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix)
  | 6 => call radix 6 7 (program returnAssignments)
  | _ => [.halt]

def pairProgram (radix : ℕ) : Program := (List.range 8).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program := ((List.range 8).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (block radix)

def clock (radix n r s count queries : ℕ) : ℕ := 80*(n+s+1)^2+
  NLAFFTClientResolventQueryCofactorProgram.clock true radix n r s count queries+
  NLAFFTClientResolventQueryCofactorProgram.clock false radix n s r count queries+80


/- Abstract imported program lists first; opaque specialization below preserves every original block and statement. Zero repeated proof credit. -/
def kernelBlockLengths (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : List ℕ := [
  (program adjointAssignments).length,abstractKernel2.length,
  (program rightAssignments).length,(abstractKernel1).length,
  (program leftAssignments).length,(abstractKernel0).length,
  (program returnAssignments).length,1]

def kernelAddress (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : ℕ := ((kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).take b).sum

def kernelCall (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b) (.copy 0 0 (kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix next)))

def kernelBlock (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : ℕ→Program
  | 0 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 0 1 (program adjointAssignments)
  | 1 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 1 2 abstractKernel2
  | 2 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 2 3 (program rightAssignments)
  | 3 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 3 4 (abstractKernel1)
  | 4 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 4 5 (program leftAssignments)
  | 5 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 5 6 (abstractKernel0)
  | 6 => kernelCall abstractKernel0 abstractKernel1 abstractKernel2 radix 6 7 (program returnAssignments)
  | _ => [.halt]

def kernelPairProgram (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix : ℕ) : Program := (List.range 8).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelBeforeBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program := ((List.range 8).take b).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

def kernelAfterBlocks (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix)

theorem kernel_block_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<8) :
    (kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=(kernelBlockLengths abstractKernel0 abstractKernel1 abstractKernel2 radix).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_program_split (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<8) :
    kernelPairProgram abstractKernel0 abstractKernel1 abstractKernel2 radix=kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelBlock abstractKernel0 abstractKernel1 abstractKernel2 radix b++kernelAfterBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelPairProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (abstractKernel0 abstractKernel1 abstractKernel2 : Program) (radix b : ℕ) (hb : b<8) :
    (kernelBeforeBlocks abstractKernel0 abstractKernel1 abstractKernel2 radix b).length=kernelAddress abstractKernel0 abstractKernel1 abstractKernel2 radix b := by
  interval_cases b <;> simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (radix b : ℕ) (hb : b<8) :
    (block radix b).length=(blockLengths radix).getD b 0 :=
  kernel_block_length (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix) (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix) (NLARectangularConjugateTranspose.transposeProgram) radix b hb

theorem program_split (radix b : ℕ) (hb : b<8) :
    pairProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b :=
  kernel_program_split (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix) (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix) (NLARectangularConjugateTranspose.transposeProgram) radix b hb

theorem beforeBlocks_length (radix b : ℕ) (hb : b<8) :
    (beforeBlocks radix b).length=address radix b :=
  kernel_beforeBlocks_length (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix) (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix) (NLARectangularConjugateTranspose.transposeProgram) radix b hb


end NLAFFTClientResolventCofactorPairProgram
