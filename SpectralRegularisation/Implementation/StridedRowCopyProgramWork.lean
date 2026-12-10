module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! A fixed ordinary strided row writer. Inputs0=rows,1=complex words per row,
2=source complex stride,3=destination complex stride,15=source,16=destination.
Every copy uses the existing exact real-word copy program. -/
noncomputable section
namespace NLAStridedRowCopyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 13209 0,.literal 13210 1,.literal 13211 2,
  .add 13200 0 13209,.add 13201 1 13209,.add 13202 2 13209,.add 13203 3 13209,
  .add 13204 15 13209,.add 13205 16 13209,
  .mul 13212 13211 13201,.mul 13213 13211 13202,.mul 13214 13211 13203,
  .mul 13215 13200 13213,.mul 13216 13200 13214,.add 13217 13205 13216,
  .literal 13206 0,.add 13207 13204 13209,.add 13208 13205 13209]

def copyAssignments : List Assignment := [
  .add 0 13212 13209,.add 15 13207 13209,.add 16 13208 13209]

def advanceAssignments : List Assignment := [
  .add 13207 13207 13213,.add 13208 13208 13214]

def returnAssignments : List Assignment := [
  .add 0 13200 13209,.add 1 13201 13209,.add 15 13205 13209,.add 16 13217 13209]

def blockLengths : List ℕ := [
  (program setupAssignments).length,1,(program copyAssignments).length,
  copyWordsProgram.length,(program advanceAssignments).length,1,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 13206 13200 (address 2) (address 6)]
  | 2 => call 2 3 (program copyAssignments)
  | 3 => call 3 4 copyWordsProgram
  | 4 => call 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 13206 13206 13210 (address 1)]
  | 6 => call 6 7 (program returnAssignments)
  | _ => [.halt]

def rowCopyProgram : Program := (List.range 8).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem rowCopyProgram_length : rowCopyProgram.length=46 := by decide

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b < 8) :
    rowCopyProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [rowCopyProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i => (block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b=call b next kernel) :
    rowCopyProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute rowCopyProgram (ticks+1) s=some (callResult b next result) := by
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
  change rowCopyProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute rowCopyProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted rowCopyProgram s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

theorem guard_instruction : rowCopyProgram[address 1]?=
    some (.indexBranchLT 13206 13200 (address 2) (address 6)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : rowCopyProgram[address 5]?=
    some (.indexAdd 13206 13206 13210 (address 1)) := by
  rw [program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLAStridedRowCopyProgram
