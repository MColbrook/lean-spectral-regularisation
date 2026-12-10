module

public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork

@[expose] public section

/-! Fixed repeated-vector division batch. The old row-loop control skeleton is reused with zero repeated proof credit. The sole callee is the checked constant ComplexQuotientArray program. -/
noncomputable section
namespace NLACauchyQuotientBatchProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 36099 0,.literal 36098 1,.literal 36097 2,
    .add 36000 0 36099,.add 36001 1 36099,.add 36002 16 36099,
    .add 36003 15 36099,.add 36004 17 36099,.add 36005 18 36099,
    .literal 36006 0,.add 36007 15 36099,.add 36008 17 36099,.mul 36009 36001 36097]

def rowAssignments : List Assignment :=
  [.add 0 36001 36099,.add 15 36007 36099,.add 16 36002 36099,.add 17 36008 36099]

def advanceAssignments : List Assignment :=
  [.add 36007 36007 36009,.add 36008 36008 36009]

def returnAssignments : List Assignment :=
  [.add 0 36000 36099,.add 1 36001 36099,.add 15 36004 36099,.add 16 36008 36099]

def blockLengths : List ℕ :=
  [(program setupAssignments).length,1,(program rowAssignments).length,
    (NLAComplexQuotientArrayProgram.arrayProgram).length,(program advanceAssignments).length,1,
      (program returnAssignments).length,1]

def address (b : ℕ) : ℕ:=((blockLengths).take b).sum
def call (b next : ℕ) (kernel : Program) : Program:=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 36006 36000 (address 2) (address 6)]
  | 2 => call 2 3 (program rowAssignments)
  | 3 => call 3 4 (NLAComplexQuotientArrayProgram.arrayProgram)
  | 4 => call 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 36006 36006 36098 (address 1)]
  | 6 => call 6 7 (program returnAssignments)
  | _ => [.halt]

def batchProgram : Program:=(List.range 8).flatMap (block)
def beforeBlocks (b : ℕ) : Program:=((List.range 8).take b).flatMap (block)
def afterBlocks (b : ℕ) : Program:=((List.range 8).drop (b+1)).flatMap (block)
def callResult (b next : ℕ) (s : MachineState) : MachineState:=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<8) : (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) :
    batchProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [batchProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) :
    batchProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<8)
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

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) : Halted (batchProgram) s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

theorem guard_instruction : (batchProgram)[address 1]?=
    some (.indexBranchLT 36006 36000 (address 2) (address 6)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : (batchProgram)[address 5]?=
    some (.indexAdd 36006 36006 36098 (address 1)) := by
  rw [program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLACauchyQuotientBatchProgram
