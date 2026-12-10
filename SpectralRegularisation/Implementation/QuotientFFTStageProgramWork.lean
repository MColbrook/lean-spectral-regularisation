module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- D, M, g, step, source and destination are ordinary runtime indices55100..55105.
The fixed leaf ABI is the root lane's actual fused signed-rotation butterfly. -/
def setupAssignments : List Assignment := [
 .literal 55290 0,.literal 55291 1,.literal 55292 2,
 .add 55200 55100 55290,.add 55201 55101 55290,.add 55202 55102 55290,
 .add 55203 55103 55290,.add 55204 55104 55290,.add 55205 55105 55290,
 .literal 55206 0,.literal 55207 0,
 .mul 55210 55200 55292,.mul 55211 55201 55292,
 .mul 55215 55203 55202,.mul 55217 55202 55201]

def resetAssignments : List Assignment := [.literal 55207 0]

def leafAssignments : List Assignment := [
 .add 62000 55200 55290,.mul 62001 55215 55207,
 .mul 55216 55206 55201,.add 55216 55216 55207,
 .mul 62002 55216 55210,.add 62002 55204 62002,
 .add 55216 55216 55217,.mul 62003 55216 55210,.add 62003 55204 62003,
 .mul 55216 55206 55211,.add 55216 55216 55207,
 .mul 62004 55216 55210,.add 62004 55205 62004,
 .add 55216 55216 55201,.mul 62005 55216 55210,.add 62005 55205 62005]

def blockLengths (leaf : Program) : List ℕ :=
  [(program setupAssignments).length,1,(program resetAssignments).length,1,
    (program leafAssignments).length,leaf.length,1,(program resetAssignments).length,1,1]

def address (leaf : Program) (b : ℕ) : ℕ := ((blockLengths leaf).take b).sum

def call (leaf : Program) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address leaf b) (.copy 0 0 (address leaf next)))

def block (leaf : Program) : ℕ → Program
  | 0 => call leaf 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 55206 55202 (address leaf 2) (address leaf 9)]
  | 2 => call leaf 2 3 (program resetAssignments)
  | 3 => [.indexBranchLT 55207 55201 (address leaf 4) (address leaf 7)]
  | 4 => call leaf 4 5 (program leafAssignments)
  | 5 => call leaf 5 6 leaf
  | 6 => [.indexAdd 55207 55207 55291 (address leaf 3)]
  | 7 => call leaf 7 8 (program resetAssignments)
  | 8 => [.indexAdd 55206 55206 55291 (address leaf 1)]
  | _ => [.halt]

def stageProgram (leaf : Program) : Program := (List.range 10).flatMap (block leaf)
def beforeBlocks (leaf : Program) (b : ℕ) : Program := ((List.range 10).take b).flatMap (block leaf)
def afterBlocks (leaf : Program) (b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block leaf)

theorem block_length (leaf : Program) (b : ℕ) (hb : b < 10) :
    (block leaf b).length=(blockLengths leaf).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (leaf : Program) (b : ℕ) (hb : b < 10) :
    stageProgram leaf=beforeBlocks leaf b++block leaf b++afterBlocks leaf b := by
  interval_cases b <;> simp [stageProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (leaf : Program) (b : ℕ) (hb : b < 10) :
    (beforeBlocks leaf b).length=address leaf b := by
  have hLengths : (List.range 10).map (fun i=>(block leaf i).length)=blockLengths leaf := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem guard_outer (leaf : Program) : (stageProgram leaf)[address leaf 1]?=
    some (.indexBranchLT 55206 55202 (address leaf 2) (address leaf 9)) := by
  rw [program_split leaf 1 (by decide),←beforeBlocks_length leaf 1 (by decide)]
  simp [block]

theorem guard_inner (leaf : Program) : (stageProgram leaf)[address leaf 3]?=
    some (.indexBranchLT 55207 55201 (address leaf 4) (address leaf 7)) := by
  rw [program_split leaf 3 (by decide),←beforeBlocks_length leaf 3 (by decide)]
  simp [block]

theorem bump_inner (leaf : Program) : (stageProgram leaf)[address leaf 6]?=
    some (.indexAdd 55207 55207 55291 (address leaf 3)) := by
  rw [program_split leaf 6 (by decide),←beforeBlocks_length leaf 6 (by decide)]
  simp [block]

theorem bump_outer (leaf : Program) : (stageProgram leaf)[address leaf 8]?=
    some (.indexAdd 55206 55206 55291 (address leaf 1)) := by
  rw [program_split leaf 8 (by decide),←beforeBlocks_length leaf 8 (by decide)]
  simp [block]

end NLAQuotientFFTStageProgram
