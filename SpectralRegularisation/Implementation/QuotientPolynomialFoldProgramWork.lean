module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs L,D,source,output at67000..03. Each source row has2D complex
coefficients; subtract its upper half from its lower half into a D-entry row. -/
def setupAssignments : List Assignment := [
 .literal 67190 0,.literal 67191 1,.literal 67192 2,
 .add 67100 67000 67190,.add 67101 67001 67190,
 .add 67102 67002 67190,.add 67103 67003 67190,
 .literal 67104 0,.add 67105 67102 67190,.add 67106 67103 67190,
 .mul 67107 67101 67192,.mul 67108 67107 67192,
 .mul 67109 67100 67107,.add 67110 67103 67109]

def rowAssignments : List Assignment := [
 .add 0 67107 67190,.add 15 67105 67190,
 .add 16 67105 67107,.add 17 67106 67190]

def advanceAssignments : List Assignment := [.add 67105 67105 67108,.add 67106 67106 67107]

def returnAssignments : List Assignment := [
 .add 0 67100 67190,.add 1 67101 67190,.add 15 67103 67190,
 .add 16 67110 67190,.add 17 67110 67190,.add 18 67110 67190]

def blockLengths : List ℕ :=
 [(program setupAssignments).length,1,(program rowAssignments).length,
  NLARealWordSubtract.subtractProgram.length,(program advanceAssignments).length,
  1,(program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => [.indexBranchLT 67104 67100 (address 2) (address 6)]
 | 2 => call 2 3 (program rowAssignments)
 | 3 => call 3 4 NLARealWordSubtract.subtractProgram
 | 4 => call 4 5 (program advanceAssignments)
 | 5 => [.indexAdd 67104 67104 67191 (address 1)]
 | 6 => call 6 7 (program returnAssignments)
 | _ => [.halt]

def foldProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<8) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) : foldProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [foldProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem guard_instruction : foldProgram[address 1]?=
    some (.indexBranchLT 67104 67100 (address 2) (address 6)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : foldProgram[address 5]?=
    some (.indexAdd 67104 67104 67191 (address 1)) := by
  rw [program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLAQuotientPolynomialFoldProgram
