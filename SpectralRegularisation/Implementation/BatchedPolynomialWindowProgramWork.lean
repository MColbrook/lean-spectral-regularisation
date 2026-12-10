module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.MemoryZeroWork

@[expose] public section

/-! A fixed strided polynomial-window gather. Inputs0=output rows,1/2=source
logical rows/cols,3=source coefficient count,4=output count,5/6=row/col start,
7/8=complex row/column strides,9=source row cap,10=output columns,
11=output coefficient shift,15=source,16=output. Each output cell is actually
zeroed; in-range cells copy the clipped source prefix at the ordinary output
coefficient shift. Clients must derive shift+sourceCount<=outputCount. Row/column
counters wrap by charged branches and additions, without division opcodes. -/
noncomputable section
namespace NLABatchedPolynomialWindowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 12719 0,.literal 12720 1,.literal 12721 2,
  .add 12700 0 12719,.add 12701 1 12719,.add 12702 2 12719,
  .add 12703 3 12719,.add 12704 4 12719,.add 12705 5 12719,.add 12706 6 12719,
  .add 12709 7 12719,.add 12710 8 12719,.add 12731 9 12719,.add 12735 10 12719,.add 12736 11 12719,
  .add 12707 15 12719,.add 12708 16 12719,
  .mul 12722 12721 12703,.mul 12723 12721 12704,
  .mul 12724 12721 12709,.mul 12725 12721 12710,.mul 12726 12700 12735,.mul 12737 12721 12736,
  .literal 12711 0,.literal 12712 0,.literal 12713 0,
  .add 12714 12705 12719,.add 12715 12706 12719,
  .mul 12727 12705 12724,.mul 12728 12706 12725,
  .add 12730 12707 12727,.add 12716 12730 12728,
  .add 12717 12716 12719,.add 12718 12708 12719]

def zeroAssignments : List Assignment := [
  .add 0 12723 12719,.add 16 12718 12719]

def availabilityAssignments : List Assignment := [
  .mul 12733 12714 12709,.sub 12732 12731 12733]

def copyAssignments (clipped : Bool) : List Assignment := [
  .mul 0 (if clipped then 12732 else 12703) 12721,
  .add 15 12717 12719,.add 16 12718 12737]

def advanceAssignments : List Assignment := [
  .add 12713 12713 12720,.add 12715 12715 12720,
  .add 12717 12717 12725,.add 12718 12718 12723]

def wrapAssignments : List Assignment := [
  .literal 12713 0,.add 12715 12706 12719,.add 12712 12712 12720,
  .add 12714 12714 12720,.add 12716 12716 12724,.add 12717 12716 12719]

def returnAssignments : List Assignment := [
  .add 0 12700 12719,.add 1 12735 12719,.add 2 12704 12719,
  .add 15 12708 12719,.add 16 12718 12719]

def blockLengths : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,1,
  (NLANaturalIndexCode.program zeroAssignments).length,NLAMemoryZero.zeroProgram.length,1,1,
  (NLANaturalIndexCode.program availabilityAssignments).length,1,
  (NLANaturalIndexCode.program (copyAssignments true)).length,
  (NLANaturalIndexCode.program (copyAssignments false)).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program advanceAssignments).length,1,
  (NLANaturalIndexCode.program wrapAssignments).length,1,
  (NLANaturalIndexCode.program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => [.indexBranchLT 12711 12726 (address 2) (address 15)]
  | 2 => call 2 3 (NLANaturalIndexCode.program zeroAssignments)
  | 3 => call 3 4 NLAMemoryZero.zeroProgram
  | 4 => [.indexBranchLT 12714 12701 (address 5) (address 11)]
  | 5 => [.indexBranchLT 12715 12702 (address 6) (address 11)]
  | 6 => call 6 7 (NLANaturalIndexCode.program availabilityAssignments)
  | 7 => [.indexBranchLT 12732 12703 (address 8) (address 9)]
  | 8 => call 8 10 (NLANaturalIndexCode.program (copyAssignments true))
  | 9 => call 9 10 (NLANaturalIndexCode.program (copyAssignments false))
  | 10 => call 10 11 copyWordsProgram
  | 11 => call 11 12 (NLANaturalIndexCode.program advanceAssignments)
  | 12 => [.indexBranchLT 12713 12735 (address 14) (address 13)]
  | 13 => call 13 14 (NLANaturalIndexCode.program wrapAssignments)
  | 14 => [.indexAdd 12711 12711 12720 (address 1)]
  | 15 => call 15 16 (NLANaturalIndexCode.program returnAssignments)
  | _ => [.halt]

def panelProgram : Program := (List.range 17).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 17).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 17).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<17) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<17) :
    panelProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [panelProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<17) :
    (beforeBlocks b).length=address b := by
  have hLengths : (List.range 17).map (fun i => (block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<17)
    (hBlock : block b=call b next kernel) :
    panelProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<17)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute panelProgram (ticks+1) s=some (callResult b next result) := by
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
  change panelProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute panelProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 16) :
    Halted panelProgram s := by
  rw [Halted,hpc,program_split 16 (by decide),←beforeBlocks_length 16 (by decide)]
  simp [block]

theorem guard_instruction : panelProgram[address 1]?=
    some (.indexBranchLT 12711 12726 (address 2) (address 15)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : panelProgram[address 14]?=
    some (.indexAdd 12711 12711 12720 (address 1)) := by
  rw [program_split 14 (by decide),←beforeBlocks_length 14 (by decide)]
  simp [block]

end NLABatchedPolynomialWindowProgram
