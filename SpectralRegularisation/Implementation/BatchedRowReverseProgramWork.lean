module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency

@[expose] public section

/-! Fixed ordinary coefficient-row reversal. Input0=rows,1=count,
15=source,16=destination. Each row executes the old exact18-entry scalar
reversal. Generic placed-call/control proof skeleton is reused from our
frozen StridedRowCopyProgramWork with zero repeated proof credit. -/
noncomputable section
namespace NLABatchedRowReverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 28150 0,.literal 28151 1,.literal 28152 2,
  .add 28140 0 28150,.add 28141 1 28150,
  .add 28142 15 28150,.add 28143 16 28150,
  .mul 28153 28152 28141,.mul 28154 28140 28153,.add 28155 28143 28154,
  .literal 28144 0,.add 28145 28142 28150,.add 28146 28143 28150]

def copyAssignments : List Assignment := [
  .add 0 28141 28150,.add 15 28145 28150,.add 16 28146 28150]

def advanceAssignments : List Assignment := [
  .add 28145 28145 28153,.add 28146 28146 28153]

def returnAssignments : List Assignment := [
  .add 0 28140 28150,.add 1 28141 28150,.add 15 28143 28150,.add 16 28155 28150]

def blockLengths : List ℕ := [
  (program setupAssignments).length,1,(program copyAssignments).length,
  NLAPolynomialReverseMachine.reverseProgram.length,(program advanceAssignments).length,1,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 28144 28140 (address 2) (address 6)]
  | 2 => call 2 3 (program copyAssignments)
  | 3 => call 3 4 NLAPolynomialReverseMachine.reverseProgram
  | 4 => call 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 28144 28144 28151 (address 1)]
  | 6 => call 6 7 (program returnAssignments)
  | _ => [.halt]

def rowReverseProgram : Program := (List.range 8).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem rowReverseProgram_length : rowReverseProgram.length=47 := by decide

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b < 8) :
    rowReverseProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [rowReverseProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length=address b := by
  have hLengths : (List.range 8).map (fun i => (block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b=call b next kernel) :
    rowReverseProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute rowReverseProgram (ticks+1) s=some (callResult b next result) := by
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
  change rowReverseProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute rowReverseProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted rowReverseProgram s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

theorem guard_instruction : rowReverseProgram[address 1]?=
    some (.indexBranchLT 28144 28140 (address 2) (address 6)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem bump_instruction : rowReverseProgram[address 5]?=
    some (.indexAdd 28144 28144 28151 (address 1)) := by
  rw [program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLABatchedRowReverseProgram
