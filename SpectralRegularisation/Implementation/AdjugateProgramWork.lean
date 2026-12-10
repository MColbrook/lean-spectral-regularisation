module

public import SpectralRegularisation.Implementation.AdjugateLayoutWork
public import SpectralRegularisation.Implementation.AdjugateMinorCallerWork
public import SpectralRegularisation.Implementation.AdjugateIndexDivisionWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantRootDraftWork

@[expose] public section

noncomputable section
namespace NLAAdjugateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
 [.literal 54098 0,.literal 54099 1,.literal 54097 2,
 .add 54000 0 54098,.add 54001 15 54098,.add 54002 16 54098,
 .sub 54003 0 54099,.literal 54004 0,.literal 54005 0,
 .mul 54006 54000 54000,.mul 54007 54006 54097,
 .add 54008 54002 54007,.mul 54009 54003 54003,.mul 54010 54009 54097,
 .add 54011 54008 54010,.add 54012 54011 54010,.add 54013 54002 54098]

def minorAssignments : List Assignment :=
 [.add 0 54000 54098,.add 1 54005 54098,.add 2 54004 54098,
 .add 15 54001 54098,.add 16 54008 54098]

def determinantAssignments : List Assignment :=
 [.add 0 54003 54098,.add 15 54008 54098,.add 17 54011 54098]

def maximumAssignments : List Assignment :=
 [.add 0 54006 54098,.add 5 54002 54098]

def divisionAssignments : List Assignment :=
 [.add 0 4 54098,.add 1 54000 54098]

def emptyAssignments : List Assignment :=
 [.literal 54020 0,.literal 54021 0,.literal 54022 0]

def selectedAssignments : List Assignment :=
 [.add 54020 2 54098,.add 54021 3 54098,.literal 54022 1]

def returnAssignments : List Assignment :=
 [.add 0 54000 54098,.add 1 54020 54098,.add 2 54021 54098,.add 3 54022 54098,
 .add 15 54002 54098,.add 16 54008 54098,.add 17 54012 54098]

def realSetupProgram : Program :=
 [.literal 32 1 1,.literal 34 0 2,.copy 33 32 3,.halt]

def rowStartProgram : Program := [.indexLiteral 54005 0 1,.copy 33 32 2,.halt]

def storeProgram : Program :=
 [.mul 8 8 33 1,.mul 9 9 33 2,.write 54013 8 3,
 .indexAdd 54013 54013 54099 4,.write 54013 9 5,.indexAdd 54013 54013 54099 6,
 .sub 33 34 33 7,.indexAdd 54005 54005 54099 8,.halt]

def rowAdvanceProgram : Program :=
 [.indexAdd 54004 54004 54099 1,.sub 32 34 32 2,.halt]

def minorProgram : Program := NLAAdjugateMinorProgram.batchProgram

def determinantProgram : Program := NLAExactPivotDeterminantDraft.determinantProgram

def maximumProgram : Program := NLAComplexArgmax.argmaxProgram

def divisionProgram : Program := NLAAdjugateIndexDivision.divisionProgram

def blockLengths : List ℕ :=
 [(program setupAssignments).length,realSetupProgram.length,1,rowStartProgram.length,1,
 (program minorAssignments).length,minorProgram.length,(program determinantAssignments).length,
 determinantProgram.length,storeProgram.length,rowAdvanceProgram.length,
 (program maximumAssignments).length,maximumProgram.length,1,(program emptyAssignments).length,
 (program divisionAssignments).length,divisionProgram.length,(program selectedAssignments).length,
 (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => call 1 2 realSetupProgram
 | 2 => [.indexBranchLT 54004 54000 (address 3) (address 11)]
 | 3 => call 3 4 rowStartProgram
 | 4 => [.indexBranchLT 54005 54000 (address 5) (address 10)]
 | 5 => call 5 6 (program minorAssignments)
 | 6 => call 6 7 minorProgram
 | 7 => call 7 8 (program determinantAssignments)
 | 8 => call 8 9 determinantProgram
 | 9 => call 9 4 storeProgram
 | 10 => call 10 2 rowAdvanceProgram
 | 11 => call 11 12 (program maximumAssignments)
 | 12 => call 12 13 maximumProgram
 | 13 => [.indexBranchLT 54000 54099 (address 14) (address 15)]
 | 14 => call 14 18 (program emptyAssignments)
 | 15 => call 15 16 (program divisionAssignments)
 | 16 => call 16 17 divisionProgram
 | 17 => call 17 18 (program selectedAssignments)
 | 18 => call 18 19 (program returnAssignments)
 | _ => [.halt]

def adjugateProgram : Program := (List.range 20).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 20).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 20).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
 {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<20) : (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<20) :
    adjugateProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [adjugateProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<20) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 20).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<20)
    (hBlock : block b=call b next kernel) :
    adjugateProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<20)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (adjugateProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (adjugateProgram)[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute (adjugateProgram) 1 (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 19) : Halted (adjugateProgram) s := by
  rw [Halted,hpc,program_split 19 (by decide),←beforeBlocks_length 19 (by decide)]
  simp [block]

end NLAAdjugateProgram
end
