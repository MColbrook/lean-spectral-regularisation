module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.ComplexOneWordWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAComplexUnitLastRowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 49590 0,.literal 49591 1,.literal 49592 2,
 .add 49540 49400 49590,.add 49541 49401 49590,
 .add 49542 49540 49591,.mul 49543 49542 49592,
 .mul 49546 49540 49592,.add 49544 49541 49546,
 .add 49545 49541 49543,.add 0 49543 49590,.add 16 49541 49590]

def copyAssignments : List Assignment := [.add 16 49544 49590]

def returnAssignments : List Assignment := [
 .add 0 49542 49590,.add 15 49541 49590,
 .add 16 49545 49590,.add 17 49545 49590]

def blockLengths (_radix : ℕ) : List ℕ := [
 (program setupAssignments).length,NLAZeroWordArray.zeroProgram.length,
 (program copyAssignments).length,NLAComplexOneWord.oneProgram.length,
 (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
 | 0 => call radix 0 1 (program setupAssignments)
 | 1 => call radix 1 2 NLAZeroWordArray.zeroProgram
 | 2 => call radix 2 3 (program copyAssignments)
 | 3 => call radix 3 4 NLAComplexOneWord.oneProgram
 | 4 => call radix 4 5 (program returnAssignments)
 | _ => [.halt]

def unitRowProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)

theorem block_length (radix b : ℕ) (hb : b<6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b<6) :
    unitRowProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [unitRowProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem fixed_code (radix : ℕ) : unitRowProgram radix=unitRowProgram 0 := by rfl

end NLAComplexUnitLastRowProgram
