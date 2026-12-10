module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryRowAppendProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 49590 0,.literal 49591 1,.literal 49592 2,
 .add 49520 49500 49590,.add 49521 49501 49590,
 .add 49522 49502 49590,.add 49523 49503 49590,
 .add 49524 49520 49591,.mul 49525 49520 49592,.add 49526 49523 49525,
 .mul 49527 49524 49592,.add 49528 49523 49527,
 .add 0 49524 49590,.add 1 49520 49590,
 .add 16 49521 49590,.add 17 49523 49590]

def copyAssignments : List Assignment := [
 .add 0 49592 49590,.add 15 49522 49590,.add 16 49526 49590]

def returnAssignments : List Assignment := [
 .add 0 49524 49590,.add 1 49520 49590,
 .add 15 49523 49590,.add 16 49528 49590,.add 17 49528 49590]

def blockLengths (_radix : ℕ) : List ℕ := [
 (program setupAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program copyAssignments).length,copyWordsProgram.length,
 (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
 | 0 => call radix 0 1 (program setupAssignments)
 | 1 => call radix 1 2 NLAPolynomialPadCopy.padCopyProgram
 | 2 => call radix 2 3 (program copyAssignments)
 | 3 => call radix 3 4 copyWordsProgram
 | 4 => call radix 4 5 (program returnAssignments)
 | _ => [.halt]

def appendProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)

theorem block_length (radix b : ℕ) (hb : b<6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b<6) :
    appendProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [appendProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem fixed_code (radix : ℕ) : appendProgram radix=appendProgram 0 := by rfl

end NLAOrdinaryRowAppendProgram
