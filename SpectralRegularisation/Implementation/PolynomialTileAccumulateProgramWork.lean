module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowExecutionWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork

@[expose] public section

/-! A constant controller for a full-width skinny polynomial output tile.
Inputs0=tile order,1/2=output rows/cols,3=coefficient count,4=row start,
15=ordinary tile values,16=old output,17=fresh temporary array. The row count
is clipped by three actual Nat subtraction instructions. Its clients establish
outputCols<=tile order and the two input spans before the temporary array. -/
noncomputable section
namespace NLAPolynomialTileAccumulateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 13408 0,.literal 13409 1,.literal 13410 2,
  .add 13400 0 13408,.add 13401 1 13408,.add 13402 2 13408,.add 13403 3 13408,
  .add 13404 4 13408,.add 13405 15 13408,.add 13406 16 13408,.add 13407 17 13408,
  .mul 13411 13402 13403,.mul 13412 13401 13411,
  .mul 13413 13400 13400,.mul 13414 13413 13403,.mul 13415 13410 13414,
  .add 13416 13407 13415,
  .sub 13417 13401 13404,.sub 13418 13400 13417,.sub 13419 13400 13418,
  .mul 13421 13400 13403,.mul 13422 13404 13411,
  .mul 13423 13410 13422,.add 13424 13406 13423]

def gatherAssignments : List Assignment := [
  .add 0 13400 13408,.add 1 13401 13408,.add 2 13402 13408,
  .add 3 13403 13408,.add 4 13403 13408,.add 5 13404 13408,
  .literal 6 0,.add 7 13411 13408,.add 8 13403 13408,.add 9 13412 13408,
  .add 10 13400 13408,.literal 11 0,.add 15 13406 13408,.add 16 13407 13408]

def alphaProgram : Program := [.literal 8 1 1,.literal 9 0 2,.halt]

def accumulateAssignments : List Assignment := [
  .add 0 13414 13408,.add 16 13405 13408,.add 17 13407 13408]

def writebackAssignments : List Assignment := [
  .add 0 13419 13408,.add 1 13411 13408,.add 2 13421 13408,
  .add 3 13411 13408,.add 15 13407 13408,.add 16 13424 13408]

def returnAssignments : List Assignment := [
  .add 0 13401 13408,.add 1 13402 13408,.add 2 13403 13408,
  .add 15 13406 13408,.add 16 13416 13408]

def blockLengths : List ℕ := [
  (program setupAssignments).length,(program gatherAssignments).length,
  NLABatchedPolynomialWindowProgram.panelProgram.length,alphaProgram.length,
  (program accumulateAssignments).length,NLAToomWeightedAccumulate.accumulateProgram.length,
  (program writebackAssignments).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => call 1 2 (program gatherAssignments)
  | 2 => call 2 3 NLABatchedPolynomialWindowProgram.panelProgram
  | 3 => call 3 4 alphaProgram
  | 4 => call 4 5 (program accumulateAssignments)
  | 5 => call 5 6 NLAToomWeightedAccumulate.accumulateProgram
  | 6 => call 6 7 (program writebackAssignments)
  | 7 => call 7 8 NLAStridedRowCopyProgram.rowCopyProgram
  | 8 => call 8 9 (program returnAssignments)
  | _ => [.halt]

def tileProgram : Program := (List.range 10).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 10).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem tileProgram_length : tileProgram.length=229 := by
  simp [tileProgram,List.range_succ,block,call,program_length,
    setupAssignments,gatherAssignments,accumulateAssignments,writebackAssignments,returnAssignments,
    alphaProgram,NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLAStridedRowCopyProgram.rowCopyProgram_length,NLAToomWeightedAccumulate.accumulateProgram_length]

theorem block_length (b : ℕ) (hb : b < 10) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b < 10) :
    tileProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [tileProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 10) :
    (beforeBlocks b).length=address b := by
  have hLengths : (List.range 10).map (fun i => (block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block b=call b next kernel) :
    tileProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute tileProgram (ticks+1) s=some (callResult b next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length b hb,Nat.add_zero]
  have hEmbed := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [hStart,←program_at_call b next kernel hb hBlock] at hEmbed
  have hAt := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock,beforeBlocks_length b hb] at hAt
  change tileProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute tileProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 9) : Halted tileProgram s := by
  rw [Halted,hpc,program_split 9 (by decide),←beforeBlocks_length 9 (by decide)]
  simp [block]

end NLAPolynomialTileAccumulateProgram
