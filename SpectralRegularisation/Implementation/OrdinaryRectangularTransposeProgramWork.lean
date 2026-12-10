module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork

@[expose] public section

/-! Ordinary rectangular transpose by a shared strided-gather call for each
source column. It neither conjugates coefficients nor pads to a square. -/
noncomputable section
namespace NLAOrdinaryRectangularTransposeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Input3200=rows,3201=columns,3202=source,3203=output. -/
def initialAssignments : List Assignment := [
  .literal 7 0,.literal 3230 0,.literal 3231 1,.literal 3232 2,
  .mul 3233 3201 3232,.mul 3234 3200 3232,
  .add 3235 3202 7,.add 3236 3203 7]

def gatherAssignments : List Assignment := [
  .literal 7 0,.add 0 3200 7,.add 16 3235 7,.add 17 3236 7,.add 20 3201 7]

def advanceAssignments : List Assignment := [
  .literal 7 0,.add 3230 3230 3231,.add 3235 3235 3232,.add 3236 3236 3234]

def returnAssignments : List Assignment := [
  .literal 7 0,.add 0 3200 7,.add 1 3201 7,.add 16 3203 7,.add 17 3236 7]

def blockLengths : List ℕ := [(program initialAssignments).length,1,
  (program gatherAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (program advanceAssignments).length,(program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program initialAssignments)
  | 1 => [.indexBranchLT 3230 3201 (address 2) (address 5)]
  | 2 => call 2 3 (program gatherAssignments)
  | 3 => call 3 4 NLAToomStridedGather.gatherProgram
  | 4 => call 4 1 (program advanceAssignments)
  | 5 => call 5 6 (program returnAssignments)
  | _ => [.halt]

def transposeProgram : Program := (List.range 7).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 7).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState := {s with pc := address next}

def prepared (b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult b next (run args {s with pc := 0})

def guardState (s : MachineState) : MachineState :=
  {s with pc := if s.indices 3230<s.indices 3201 then address 2 else address 5}

def transposeClock (rows cols : ℕ) : ℕ := cols*(11*rows+21)+16

theorem block_length (b : ℕ) (hb : b<7) :
    (block b).length=(blockLengths ).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (b : ℕ) (hb : b<7) :
    transposeProgram =beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [transposeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<7) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) :
    transposeProgram =embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (transposeProgram ) (ticks+1) initial=some (callResult b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks b).length source=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc := address b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [←root_at_call b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←root_at_call b next kernel hb hBlock] at hFetch
  change transposeProgram[(beforeBlocks b).length+result.pc]?=
    some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute transposeProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult b next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn


theorem guard_execute (s : MachineState) (hpc : s.pc=address 1) :
    execute (transposeProgram ) 1 s=some (guardState s) := by
  have hFetch : (transposeProgram )[address 1]?=
      some (.indexBranchLT 3230 3201 (address 2) (address 5)) := by
    rw [root_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks 1) (afterBlocks 1)
        (.indexBranchLT 3230 3201 (address 2) (address 5))
  simp [execute,step,hpc,hFetch,guardState]

theorem root_halted (s : MachineState) (hpc : s.pc=address 6) :
    Halted (transposeProgram ) s := by
  change (transposeProgram )[s.pc]?=some .halt
  rw [hpc,root_split 6 (by decide),←beforeBlocks_length 6 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 6) (afterBlocks 6) .halt

end NLAOrdinaryRectangularTransposeProgram
