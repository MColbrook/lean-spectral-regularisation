module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateProgramWork

@[expose] public section

/-! Actual overlapping shifted row addition. The source has ordinary layout
(rows,cols,inputCount); each row is added to the matching output column after
initialShift+row*step coefficients, clipped to the output coefficient count.
The source span precedes the output. No polynomial or shift table is input. -/
noncomputable section
namespace NLABatchedPolynomialJoinProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 16508 0,.literal 16509 1,.literal 16510 2,
  .add 16500 0 16508,.add 16501 1 16508,.add 16502 2 16508,.add 16503 3 16508,
  .add 16504 4 16508,.add 16505 5 16508,.add 16506 15 16508,.add 16507 16 16508,
  .mul 16511 16510 16502,.mul 16512 16510 16503,
  .mul 16513 16500 16501,.mul 16514 16513 16502,.mul 16515 16510 16514,
  .mul 16518 16501 16503,.mul 16516 16510 16518,.add 16517 16507 16516,
  .literal 16600 0,.add 16602 16505 16508,.add 16603 16506 16508]

def alphaProgram : Program := [.literal 8 1 1,.literal 9 0 2,.halt]

def rowAssignments : List Assignment := [
  .sub 16520 16503 16602,.sub 16521 16502 16520,.sub 16522 16502 16521,
  .mul 16523 16510 16602,.add 16604 16507 16523,.literal 16601 0]

def addAssignments : List Assignment := [
  .add 0 16522 16508,.add 16 16603 16508,.add 17 16604 16508]

def pointerAssignments : List Assignment := [
  .add 16603 16603 16511,.add 16604 16604 16512]

def shiftAssignments : List Assignment := [.add 16602 16602 16504]

def returnAssignments : List Assignment := [
  .add 0 16501 16508,.add 1 16503 16508,.add 15 16507 16508,.add 16 16517 16508]

def blockLengths : List ℕ := [
  (program setupAssignments).length,alphaProgram.length,1,(program rowAssignments).length,1,
  (program addAssignments).length,NLAToomWeightedAccumulate.accumulateProgram.length,
  (program pointerAssignments).length,1,(program shiftAssignments).length,1,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => call 1 2 alphaProgram
  | 2 => [.indexBranchLT 16600 16500 (address 3) (address 11)]
  | 3 => call 3 4 (program rowAssignments)
  | 4 => [.indexBranchLT 16601 16501 (address 5) (address 9)]
  | 5 => call 5 6 (program addAssignments)
  | 6 => call 6 7 NLAToomWeightedAccumulate.accumulateProgram
  | 7 => call 7 8 (program pointerAssignments)
  | 8 => [.indexAdd 16601 16601 16509 (address 4)]
  | 9 => call 9 10 (program shiftAssignments)
  | 10 => [.indexAdd 16600 16600 16509 (address 2)]
  | 11 => call 11 12 (program returnAssignments)
  | _ => [.halt]

def joinProgram : Program := (List.range 13).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 13).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 13).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem joinProgram_length : joinProgram.length=79 := by
  simp [joinProgram,List.range_succ,block,call,program_length,
    setupAssignments,alphaProgram,rowAssignments,addAssignments,pointerAssignments,
    shiftAssignments,returnAssignments,NLAToomWeightedAccumulate.accumulateProgram_length]

theorem block_length (b : ℕ) (hb : b<13) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<13) :
    joinProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [joinProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<13) :
    (beforeBlocks b).length=address b := by
  have hLengths : (List.range 13).map (fun i => (block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<13)
    (hBlock : block b=call b next kernel) :
    joinProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<13)
    (hBlock : block b=call b next kernel) (s result : MachineState) (hpc : s.pc=address b)
    (ticks : ℕ) (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute joinProgram (ticks+1) s=some (callResult b next result) := by
  let source : MachineState:={s with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length b hb,Nat.add_zero]
  have hEmbed:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [hStart,←program_at_call b next kernel hb hBlock] at hEmbed
  have hAt:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock,beforeBlocks_length b hb] at hAt
  change joinProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute joinProgram 1 (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 12) : Halted joinProgram s := by
  rw [Halted,hpc,program_split 12 (by decide),←beforeBlocks_length 12 (by decide)]
  simp [block]

end NLABatchedPolynomialJoinProgram

