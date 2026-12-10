module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual row-by-row deleted-row/deleted-column copy. Generic relocated-call control is reused from the frozen batch skeleton with zero repeated proof credit. -/
noncomputable section
namespace NLAAdjugateMinorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
 [.literal 52098 0,.literal 52099 1,.literal 52097 2,
 .add 52000 0 52098,.sub 52001 0 52099,.add 52002 15 52098,.add 52003 16 52098,
 .add 52004 1 52098,.add 52005 2 52098,.literal 52006 0]

def prefixAssignments : List Assignment :=
 [.mul 52008 52007 52000,.mul 52008 52008 52097,.add 52008 52002 52008,
 .mul 52009 52006 52001,.mul 52009 52009 52097,.add 52009 52003 52009,
 .mul 0 52005 52097,.add 15 52008 52098,.add 16 52009 52098]

def suffixAssignments : List Assignment :=
 [.mul 52010 52005 52097,.add 16 52009 52010,
 .add 52010 52010 52097,.add 15 52008 52010,
 .sub 0 52001 52005,.mul 0 0 52097]

def returnAssignments : List Assignment :=
 [.mul 52010 52001 52001,.mul 52010 52010 52097,.add 52010 52003 52010,
 .add 0 52001 52098,.add 15 52003 52098,.add 16 52010 52098]

def blockLengths : List ℕ :=
 [(program setupAssignments).length,1,1,1,1,(program prefixAssignments).length,
 copyWordsProgram.length,(program suffixAssignments).length,copyWordsProgram.length,
 1,(program returnAssignments).length,1]

def address (b : ℕ) : ℕ:=((blockLengths).take b).sum

def call (b next : ℕ) (kernel : Program) : Program:=
 kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ→Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => [.indexBranchLT 52006 52001 (address 2) (address 10)]
 | 2 => [.indexBranchLT 52006 52004 (address 3) (address 4)]
 | 3 => [.indexAdd 52007 52006 52098 (address 5)]
 | 4 => [.indexAdd 52007 52006 52099 (address 5)]
 | 5 => call 5 6 (program prefixAssignments)
 | 6 => call 6 7 copyWordsProgram
 | 7 => call 7 8 (program suffixAssignments)
 | 8 => call 8 9 copyWordsProgram
 | 9 => [.indexAdd 52006 52006 52099 (address 1)]
 | 10 => call 10 11 (program returnAssignments)
 | _ => [.halt]

def batchProgram : Program:=(List.range 12).flatMap block

def beforeBlocks (b : ℕ) : Program:=((List.range 12).take b).flatMap block

def afterBlocks (b : ℕ) : Program:=((List.range 12).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState:=
 {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<12) : (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<12) :
    batchProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [batchProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<12) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 12).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block b=call b next kernel) :
    batchProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (batchProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (batchProgram)[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute (batchProgram) 1 (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 11) : Halted (batchProgram) s := by
  rw [Halted,hpc,program_split 11 (by decide),←beforeBlocks_length 11 (by decide)]
  simp [block]

theorem guard_instruction : (batchProgram)[address 1]?=
    some (.indexBranchLT 52006 52001 (address 2) (address 10)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : (batchProgram)[address 9]?=
    some (.indexAdd 52006 52006 52099 (address 1)) := by
  rw [program_split 9 (by decide),←beforeBlocks_length 9 (by decide)]
  simp [block]

end NLAAdjugateMinorProgram

end
