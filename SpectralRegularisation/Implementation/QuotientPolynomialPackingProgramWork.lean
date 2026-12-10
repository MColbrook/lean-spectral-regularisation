module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Raw m,b,source,output at66000..66003. Builds a zero-padded2m by2b
coefficient table from the m*b original coefficients; no packed table is supplied. -/
def setupAssignments : List Assignment := [
 .literal 66190 0,.literal 66191 1,.literal 66192 2,
 .add 66100 66000 66190,.add 66101 66001 66190,
 .add 66102 66002 66190,.add 66103 66003 66190,
 .literal 66104 0,.add 66105 66102 66190,.add 66106 66103 66190,
 .mul 66107 66101 66192,.mul 66108 66107 66192,
 .mul 66109 66100 66192,.mul 66110 66109 66108,
 .add 66111 66103 66110,.add 0 66110 66190,.add 16 66103 66190]

def rowAssignments : List Assignment := [
 .add 0 66101 66190,.add 16 66105 66190,.add 17 66106 66190,.add 20 66191 66190]

def advanceAssignments : List Assignment := [.add 66105 66105 66107,.add 66106 66106 66108]

def returnAssignments : List Assignment := [
 .add 0 66109 66190,.add 1 66107 66190,.add 15 66103 66190,
 .add 16 66111 66190,.add 17 66111 66190,.add 18 66111 66190]

def blockLengths : List ℕ :=
  [(program setupAssignments).length,NLAZeroWordArray.zeroProgram.length,1,
    (program rowAssignments).length,NLAToomStridedGather.gatherProgram.length,
    (program advanceAssignments).length,1,(program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => call 1 2 NLAZeroWordArray.zeroProgram
  | 2 => [.indexBranchLT 66104 66100 (address 3) (address 7)]
  | 3 => call 3 4 (program rowAssignments)
  | 4 => call 4 5 NLAToomStridedGather.gatherProgram
  | 5 => call 5 6 (program advanceAssignments)
  | 6 => [.indexAdd 66104 66104 66191 (address 2)]
  | 7 => call 7 8 (program returnAssignments)
  | _ => [.halt]

def packingProgram : Program := (List.range 9).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 9).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b < 9) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b < 9) : packingProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [packingProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 9) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 9).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem guard_instruction : packingProgram[address 2]?=
    some (.indexBranchLT 66104 66100 (address 3) (address 7)) := by
  rw [program_split 2 (by decide),←beforeBlocks_length 2 (by decide)]
  simp [block]

theorem bump_instruction : packingProgram[address 6]?=
    some (.indexAdd 66104 66104 66191 (address 2)) := by
  rw [program_split 6 (by decide),←beforeBlocks_length 6 (by decide)]
  simp [block]

end NLAQuotientPolynomialPackingProgram
