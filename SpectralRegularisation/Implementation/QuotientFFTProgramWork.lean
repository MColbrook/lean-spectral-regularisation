module

public import SpectralRegularisation.Implementation.QuotientFFTStageRootWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Ordinary runtime input: ell,D,step,source,arena at63000..63004.
The power and half programs are static checked code, not runtime oracles. -/
def setupAssignments : List Assignment := [
 .literal 63190 0,.literal 63191 1,.literal 63192 2,
 .add 63100 63000 63190,.add 63101 63001 63190,.add 63102 63002 63190,
 .add 63103 63003 63190,.add 63104 63004 63190,
 .literal 63105 0,.literal 63106 1,
 .add 63107 63103 63190,.add 63108 63104 63190,.add 62300 63100 63190]

def allocationAssignments : List Assignment := [
 .add 63110 62301 63190,.mul 63111 63110 63101,.mul 63112 63111 63192,
 .add 63109 63104 63112,.add 63113 63110 63190,.add 63116 63109 63112]

def halfAssignments : List Assignment := [.add 62200 63113 63190]

def stageAssignments : List Assignment := [
 .add 63114 62201 63190,.add 55100 63101 63190,.add 55101 63106 63190,
 .add 55102 63114 63190,.add 55103 63102 63190,.add 55104 63107 63190,
 .add 55105 63108 63190]

def advanceAssignments : List Assignment := [
 .add 63107 63108 63190,.add 63115 63108 63190,
 .add 63108 63109 63190,.add 63109 63115 63190,
 .mul 63106 63106 63192,.add 63113 63114 63190]

def returnAssignments : List Assignment := [
 .add 0 63110 63190,.add 1 63101 63190,.add 2 63102 63190,
 .add 15 63107 63190,.add 16 63104 63190,.add 17 63116 63190,.add 18 63116 63190]

def blockLengths (half power : Program) : List ℕ :=
  [(program setupAssignments).length,power.length,(program allocationAssignments).length,1,
    (program halfAssignments).length,half.length,(program stageAssignments).length,
    NLAQuotientFFTStageRoot.stageCode.length,(program advanceAssignments).length,1,
    (program returnAssignments).length,1]

def address (half power : Program) (b : ℕ) : ℕ := ((blockLengths half power).take b).sum

def call (half power : Program) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address half power b) (.copy 0 0 (address half power next)))

def block (half power : Program) : ℕ → Program
  | 0 => call half power 0 1 (program setupAssignments)
  | 1 => call half power 1 2 power
  | 2 => call half power 2 3 (program allocationAssignments)
  | 3 => [.indexBranchLT 63105 63100 (address half power 4) (address half power 10)]
  | 4 => call half power 4 5 (program halfAssignments)
  | 5 => call half power 5 6 half
  | 6 => call half power 6 7 (program stageAssignments)
  | 7 => call half power 7 8 NLAQuotientFFTStageRoot.stageCode
  | 8 => call half power 8 9 (program advanceAssignments)
  | 9 => [.indexAdd 63105 63105 63191 (address half power 3)]
  | 10 => call half power 10 11 (program returnAssignments)
  | _ => [.halt]

def fftProgram (half power : Program) : Program := (List.range 12).flatMap (block half power)
def beforeBlocks (half power : Program) (b : ℕ) : Program := ((List.range 12).take b).flatMap (block half power)
def afterBlocks (half power : Program) (b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block half power)

theorem block_length (half power : Program) (b : ℕ) (hb : b < 12) :
    (block half power b).length=(blockLengths half power).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (half power : Program) (b : ℕ) (hb : b < 12) :
    fftProgram half power=beforeBlocks half power b++block half power b++afterBlocks half power b := by
  interval_cases b <;> simp [fftProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (half power : Program) (b : ℕ) (hb : b < 12) :
    (beforeBlocks half power b).length=address half power b := by
  have hLengths : (List.range 12).map (fun i=>(block half power i).length)=blockLengths half power := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem guard_instruction (half power : Program) : (fftProgram half power)[address half power 3]?=
    some (.indexBranchLT 63105 63100 (address half power 4) (address half power 10)) := by
  rw [program_split half power 3 (by decide),←beforeBlocks_length half power 3 (by decide)]
  simp [block]

theorem bump_instruction (half power : Program) : (fftProgram half power)[address half power 9]?=
    some (.indexAdd 63105 63105 63191 (address half power 3)) := by
  rw [program_split half power 9 (by decide),←beforeBlocks_length half power 9 (by decide)]
  simp [block]

end NLAQuotientFFTProgram
