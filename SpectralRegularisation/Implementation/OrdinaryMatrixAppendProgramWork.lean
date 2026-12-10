module

public import SpectralRegularisation.Implementation.OrdinaryRowAppendCallsWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryMatrixAppendProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 49790 0,.literal 49791 1,.literal 49792 2,
 .add 49700 49600 49790,.add 49701 49601 49790,.add 49702 49602 49790,
 .add 49703 49603 49790,.add 49704 49604 49790,
 .literal 49705 0,.add 49706 49602 49790,.add 49707 49603 49790,
 .add 49708 49604 49790,.mul 49709 49701 49792,
 .add 49711 49701 49791,.mul 49710 49711 49792]

def rowAssignments : List Assignment := [
 .add 49500 49701 49790,.add 49501 49706 49790,
 .add 49502 49707 49790,.add 49503 49708 49790]

def advanceAssignments : List Assignment := [
 .add 49706 49706 49709,.add 49707 49707 49792,.add 49708 49708 49710]

def returnAssignments : List Assignment := [
 .add 0 49700 49790,.add 1 49711 49790,.add 15 49704 49790,
 .add 16 49708 49790,.add 17 49708 49790]

def blockLengths : List ℕ :=
  [(program setupAssignments).length,1,(program rowAssignments).length,
    (NLAOrdinaryRowAppendProgram.appendProgram 0).length,(program advanceAssignments).length,1,
      (program returnAssignments).length,1]

def address (b : ℕ) : ℕ:=((blockLengths).take b).sum
def call (b next : ℕ) (kernel : Program) : Program:=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 49705 49700 (address 2) (address 6)]
  | 2 => call 2 3 (program rowAssignments)
  | 3 => call 3 4 (NLAOrdinaryRowAppendProgram.appendProgram 0)
  | 4 => call 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 49705 49705 49791 (address 1)]
  | 6 => call 6 7 (program returnAssignments)
  | _ => [.halt]

def matrixProgram : Program:=(List.range 8).flatMap (block)
def beforeBlocks (b : ℕ) : Program:=((List.range 8).take b).flatMap (block)
def afterBlocks (b : ℕ) : Program:=((List.range 8).drop (b+1)).flatMap (block)
def callResult (b next : ℕ) (s : MachineState) : MachineState:=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<8) : (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) :
    matrixProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [matrixProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) :
    matrixProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (matrixProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (matrixProgram)[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute (matrixProgram) 1 (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) : Halted (matrixProgram) s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

theorem guard_instruction : (matrixProgram)[address 1]?=
    some (.indexBranchLT 49705 49700 (address 2) (address 6)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : (matrixProgram)[address 5]?=
    some (.indexAdd 49705 49705 49791 (address 1)) := by
  rw [program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLAOrdinaryMatrixAppendProgram
