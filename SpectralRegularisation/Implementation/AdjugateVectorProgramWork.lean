module

public import SpectralRegularisation.Implementation.AdjugateCallerWork
public import SpectralRegularisation.Implementation.AdjugateVectorLayoutWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment :=
 [.literal 55098 0,.literal 55099 1,.literal 55097 2,
 .add 55000 0 55098,.add 55001 15 55098,.add 55002 17 55098,
 .mul 55008 55000 55097,.add 55003 55002 55008,.add 55004 55003 55008,
 .add 55005 1 55098,.add 55006 2 55098,.add 55007 3 55098,
 .mul 55009 55006 55097,.add 55009 55001 55009,
 .mul 55010 55005 55000,.mul 55010 55010 55097,.add 55010 55001 55010]

def columnAssignments : List Assignment :=
 [.add 0 55000 55098,.literal 1 1,.add 2 55000 55098,.literal 3 1,
 .add 15 55009 55098,.add 16 55002 55098]

def rowAssignments : List Assignment :=
 [.literal 0 1,.add 1 55000 55098,.add 2 55000 55098,.add 3 55000 55098,
 .add 15 55010 55098,.add 16 55003 55098]

def returnAssignments : List Assignment :=
 [.add 0 55000 55098,.add 1 55005 55098,.add 2 55006 55098,.add 3 55007 55098,
 .add 15 55001 55098,.add 16 55002 55098,.add 17 55003 55098,.add 18 55004 55098]

def saveProgram : Program := [.copy 40 0 1,.halt]

def restoreProgram : Program := [.copy 0 40 1,.halt]

def adjugateKernel : Program := NLAAdjugateProgram.adjugateProgram

def rowCopyKernel : Program := NLAStridedRowCopyProgram.rowCopyProgram

def blockLengths : List ℕ :=
 [adjugateKernel.length,(program cacheAssignments).length,saveProgram.length,1,
 (program columnAssignments).length,rowCopyKernel.length,
 (program rowAssignments).length,rowCopyKernel.length,
 (program returnAssignments).length,restoreProgram.length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
 | 0 => call 0 1 adjugateKernel
 | 1 => call 1 2 (program cacheAssignments)
 | 2 => call 2 3 saveProgram
 | 3 => [.indexBranchLT 55000 55099 (address 8) (address 4)]
 | 4 => call 4 5 (program columnAssignments)
 | 5 => call 5 6 rowCopyKernel
 | 6 => call 6 7 (program rowAssignments)
 | 7 => call 7 8 rowCopyKernel
 | 8 => call 8 9 (program returnAssignments)
 | 9 => call 9 10 restoreProgram
 | _ => [.halt]

def vectorProgram : Program := (List.range 11).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 11).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
 {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<11) : (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<11) :
    vectorProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [vectorProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<11) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 11).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block b=call b next kernel) :
    vectorProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (vectorProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (vectorProgram)[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute (vectorProgram) 1 (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 10) : Halted (vectorProgram) s := by
  rw [Halted,hpc,program_split 10 (by decide),←beforeBlocks_length 10 (by decide)]
  simp [block]


end NLAAdjugateVectorProgram
end
