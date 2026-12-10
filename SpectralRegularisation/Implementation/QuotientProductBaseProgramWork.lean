module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork
public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Raw capacity,left,right,output,temp at71000..04. The old checked
multiplier is used only as the bounded BFS leaf. Its uncertified final zero
coefficient is explicitly written before copying the full2N-vector. -/
def setupAssignments : List Assignment := [
 .literal 71190 0,.literal 71191 1,.literal 71192 2,.literal 71193 138,
 .add 71100 71000 71190,.add 71101 71001 71190,.add 71102 71002 71190,
 .add 71103 71003 71190,.add 71104 71004 71190,
 .mul 71105 71100 71192,.mul 71106 71105 71192,
 .mul 71107 71100 71193,.add 71107 71104 71107,
 .sub 71108 71106 71192,.add 71108 71104 71108,
 .add 0 71100 71190,.add 1 71100 71190,
 .add 15 71101 71190,.add 16 71102 71190,.add 17 71104 71190,.add 18 71104 71106]

def zeroAssignments : List Assignment := [.literal 0 2,.add 16 71108 71190]
def copyAssignments : List Assignment := [
 .add 0 71105 71190,.add 16 71104 71190,.add 17 71103 71190,.add 20 71191 71190]
def returnAssignments : List Assignment := [
 .add 0 71105 71190,.add 15 71103 71190,.add 16 71107 71190,
 .add 17 71107 71190,.add 18 71107 71190]

def blockLengths : List ℕ :=
 [(program setupAssignments).length,(NLAToomRootProgram.rootProgram 2).length,
  (program zeroAssignments).length,NLAZeroWordArray.zeroProgram.length,
  (program copyAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (program returnAssignments).length,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ→Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => call 1 2 (NLAToomRootProgram.rootProgram 2)
 | 2 => call 2 3 (program zeroAssignments)
 | 3 => call 3 4 NLAZeroWordArray.zeroProgram
 | 4 => call 4 5 (program copyAssignments)
 | 5 => call 5 6 NLAToomStridedGather.gatherProgram
 | 6 => call 6 7 (program returnAssignments)
 | _ => [.halt]
def baseProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<8) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) : baseProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [baseProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAQuotientProductBaseProgram
