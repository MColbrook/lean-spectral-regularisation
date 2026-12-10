module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendLoopWork
public import SpectralRegularisation.Implementation.OrdinaryComplexConcatenateProgramWork
public import SpectralRegularisation.Implementation.ComplexUnitLastRowProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilAugmentationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 49947 0,.literal 49948 1,.literal 49949 2,
 .add 49920 49900 49947,.add 49921 49901 49947,.add 49922 49902 49947,
 .add 49923 49903 49947,.add 49924 49904 49947,
 .add 49925 49905 49947,.add 49926 49906 49947,.add 49927 49907 49947,
 .add 49928 49921 49948,.mul 49929 49921 49949,.add 49930 49927 49929,
 .mul 49932 49921 49928,.mul 49931 49932 49949,.add 49933 49930 49931,
 .mul 49934 49928 49949,.add 49935 49933 49934,
 .mul 49936 49921 49920,.mul 49937 49928 49920,
 .mul 49938 49937 49949,.add 49939 49935 49938,.add 49940 49939 49938,
 .add 0 49929 49947,.add 16 49927 49947]

def kTopAssignments : List Assignment := [
 .add 49600 49921 49947,.add 49601 49921 49947,.add 49602 49922 49947,
 .add 49603 49927 49947,.add 49604 49930 49947]

def kBottomAssignments : List Assignment := [
 .add 49400 49921 49947,.add 49401 49933 49947]

def leftAssignments : List Assignment := [
 .add 49650 49936 49947,.add 49651 49920 49947,.add 49652 49923 49947,
 .add 49653 49926 49947,.add 49654 49935 49947]

def rightAssignments : List Assignment := [
 .add 49600 49920 49947,.add 49601 49921 49947,.add 49602 49924 49947,
 .add 49603 49925 49947,.add 49604 49939 49947]

def returnAssignments : List Assignment := [
 .add 0 49920 49947,.add 1 49928 49947,.add 15 49930 49947,
 .add 16 49935 49947,.add 17 49939 49947,.add 18 49940 49947]

def blockLengths (_radix : ℕ) : List ℕ := [
 (program setupAssignments).length,NLAZeroWordArray.zeroProgram.length,
 (program kTopAssignments).length,NLAOrdinaryMatrixAppendProgram.matrixProgram.length,
 (program kBottomAssignments).length,(NLAComplexUnitLastRowProgram.unitRowProgram 0).length,
 (program leftAssignments).length,(NLAOrdinaryComplexConcatenateProgram.concatProgram 0).length,
 (program rightAssignments).length,NLAOrdinaryMatrixAppendProgram.matrixProgram.length,
 (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
 | 0 => call radix 0 1 (program setupAssignments)
 | 1 => call radix 1 2 NLAZeroWordArray.zeroProgram
 | 2 => call radix 2 3 (program kTopAssignments)
 | 3 => call radix 3 4 NLAOrdinaryMatrixAppendProgram.matrixProgram
 | 4 => call radix 4 5 (program kBottomAssignments)
 | 5 => call radix 5 6 (NLAComplexUnitLastRowProgram.unitRowProgram 0)
 | 6 => call radix 6 7 (program leftAssignments)
 | 7 => call radix 7 8 (NLAOrdinaryComplexConcatenateProgram.concatProgram 0)
 | 8 => call radix 8 9 (program rightAssignments)
 | 9 => call radix 9 10 NLAOrdinaryMatrixAppendProgram.matrixProgram
 | 10 => call radix 10 11 (program returnAssignments)
 | _ => [.halt]

def augmentationProgram (radix : ℕ) : Program := (List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block radix)

def clock (n k : ℕ) : ℕ :=
 NLAOrdinaryMatrixAppendLoop.matrixClock k k+
 NLAOrdinaryMatrixAppendLoop.matrixClock n k+
 12*(k*n+n)+8*k+8*(k+1)+200

theorem block_length (radix b : ℕ) (hb : b<12) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b<12) :
    augmentationProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [augmentationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<12) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem fixed_code (radix : ℕ) : augmentationProgram radix=augmentationProgram 0 := by rfl

end NLAReferenceCauchyPencilAugmentationProgram
