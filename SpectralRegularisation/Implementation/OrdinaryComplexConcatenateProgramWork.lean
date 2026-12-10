module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexConcatenateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 49890 0,.literal 49891 2,
 .add 49800 49650 49890,.add 49801 49651 49890,
 .add 49802 49652 49890,.add 49803 49653 49890,.add 49804 49654 49890,
 .mul 49805 49800 49891,.mul 49806 49801 49891,
 .add 49807 49804 49805,.add 49808 49807 49806,
 .add 49809 49800 49801,
 .add 0 49805 49890,.add 15 49802 49890,.add 16 49804 49890]

def copyAssignments : List Assignment := [
 .add 0 49806 49890,.add 15 49803 49890,.add 16 49807 49890]

def returnAssignments : List Assignment := [
 .add 0 49809 49890,.add 15 49804 49890,
 .add 16 49808 49890,.add 17 49808 49890]

def blockLengths (_radix : ℕ) : List ℕ := [
 (program setupAssignments).length,copyWordsProgram.length,
 (program copyAssignments).length,copyWordsProgram.length,
 (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
 | 0 => call radix 0 1 (program setupAssignments)
 | 1 => call radix 1 2 copyWordsProgram
 | 2 => call radix 2 3 (program copyAssignments)
 | 3 => call radix 3 4 copyWordsProgram
 | 4 => call radix 4 5 (program returnAssignments)
 | _ => [.halt]

def concatProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)

theorem block_length (radix b : ℕ) (hb : b<6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b<6) :
    concatProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [concatProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem fixed_code (radix : ℕ) : concatProgram radix=concatProgram 0 := by rfl

end NLAOrdinaryComplexConcatenateProgram
