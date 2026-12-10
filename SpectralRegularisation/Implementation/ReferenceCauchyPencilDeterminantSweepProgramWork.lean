module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantNodeRootWork

@[expose] public section

/-! Author controller for N actual determinant calls at stable node-major matrices. Each
call resets the SAME dead scratch arena; only the output array is retained. Ordinary
inputs43400=N,43401=k,43402=matrices, 43403=P0 values,43404=output,43405=scratch. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantSweep
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 43407 0,.literal 43408 1,.literal 43409 2,
  .add 43406 43407 43407,.mul 43410 43401 43401,.mul 43410 43410 43409]

def nodeAssignments : List Assignment := [
  .add 43200 43401 43407,.mul 43411 43406 43410,
  .add 43201 43402 43411,.add 43202 43405 43407,
  .mul 43412 43406 43409,.add 43203 43403 43412,.add 43204 43404 43412]

def blockLengths : List ℕ := [(program setupAssignments).length,1,
  (program nodeAssignments).length,NLAReferenceCauchyPencilDeterminantNode.nodeProgram.length,1,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ→Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 43406 43400 (address 2) (address 5)]
  | 2 => call 2 3 (program nodeAssignments)
  | 3 => call 3 4 NLAReferenceCauchyPencilDeterminantNode.nodeProgram
  | 4 => [.indexAdd 43406 43406 43408 (address 1)]
  | _ => [.halt]

def sweepProgram : Program := (List.range 6).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 6).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<6) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem sweep_split (b : ℕ) (hb : b<6) :
    sweepProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [sweepProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<6) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem sweep_at_call (b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block b=call b next kernel) :
    sweepProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [sweep_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute sweepProgram (ticks+1) initial=some (callResult b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length start=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks start result he
  rw [←sweep_at_call b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←sweep_at_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length b hb] using
    NLAToomDFSController.copy_self_execute sweepProgram (relocateState (beforeBlocks b).length result)
      (address next) hFetch

theorem guard_fetch (s : MachineState) (hp : s.pc=address 1) :
    sweepProgram[s.pc]?=some (.indexBranchLT 43406 43400 (address 2) (address 5)) := by
  rw [hp,sweep_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 1) (afterBlocks 1) (.indexBranchLT 43406 43400 (address 2) (address 5))

theorem advance_fetch (s : MachineState) (hp : s.pc=address 4) :
    sweepProgram[s.pc]?=some (.indexAdd 43406 43406 43408 (address 1)) := by
  rw [hp,sweep_split 4 (by decide),←beforeBlocks_length 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 4) (afterBlocks 4) (.indexAdd 43406 43406 43408 (address 1))

theorem sweep_halted (s : MachineState) (hp : s.pc=address 5) : Halted sweepProgram s := by
  change sweepProgram[s.pc]?=some .halt
  rw [hp,sweep_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 5) (afterBlocks 5) .halt

end NLAReferenceCauchyPencilDeterminantSweep
