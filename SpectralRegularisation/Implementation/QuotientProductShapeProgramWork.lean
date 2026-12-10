module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork
public import SpectralRegularisation.Implementation.RootFFTIndexPowerWork
public import SpectralRegularisation.Implementation.RootFFTIndexHalvingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductShapeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootFFTIndexPrimitives

/-- Reads only exponent73100 and arena73102. Actual half/power calls compute
all dyadic node dimensions and pointers, with arbitrary initial scratch. -/
def setupAssignments : List Assignment := [
 .literal 73290 0,.literal 73291 1,.literal 73292 2,.literal 73293 4,
 .literal 73294 12,.literal 73295 20,.literal 73296 28,.literal 73297 44,.literal 73298 256,
 .add 62300 73100 73290]
def countAssignments : List Assignment := [.add 73101 62301 73290,.add 62200 73100 73290]
def halfAssignments : List Assignment := [
 .add 73200 62201 73290,.add 73113 62202 73290,.add 73201 73200 73113,
 .add 73111 73200 73291,.add 73114 73201 73291,
 .add 73112 73113 73291,.mul 73112 73112 73292,.add 62300 73200 73290]
def blockAssignments : List Assignment := [.add 73107 62301 73290,.add 62300 73201 73290]
def layoutAssignments : List Assignment := [
 .add 73108 62301 73290,.mul 73109 73107 73292,.mul 73110 73108 73292,
 .mul 73202 73101 73293,.add 73116 73102 73202,
 .mul 73202 73101 73294,.add 73117 73102 73202,
 .mul 73202 73101 73295,.add 73118 73102 73202,
 .mul 73202 73101 73296,.add 73119 73102 73202,
 .mul 73202 73101 73297,.add 73120 73102 73202,
 .mul 73202 73101 73298,.add 73115 73102 73202]

def blockLengths : List ℕ :=
 [(program setupAssignments).length,powerProgram.length,(program countAssignments).length,
  halvingProgram.length,(program halfAssignments).length,powerProgram.length,
  (program blockAssignments).length,powerProgram.length,(program layoutAssignments).length,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ→Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => call 1 2 powerProgram
 | 2 => call 2 3 (program countAssignments)
 | 3 => call 3 4 halvingProgram
 | 4 => call 4 5 (program halfAssignments)
 | 5 => call 5 6 powerProgram
 | 6 => call 6 7 (program blockAssignments)
 | 7 => call 7 8 powerProgram
 | 8 => call 8 9 (program layoutAssignments)
 | _ => [.halt]
def shapeProgram : Program := (List.range 10).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 10).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<10) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<10) : shapeProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [shapeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<10) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 10).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAQuotientProductShapeProgram
