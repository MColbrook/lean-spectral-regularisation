module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantStoreWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantRootDraftWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

/-! Author controller: the actual determinant is called, then multiplied by
the retained P0 value and stored below reusable determinant scratch. No
future determinant, factor or execution trace is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantNode
open DeterministicSpectralRegularisation NLANaturalIndexCode

def assignments : List Assignment := [
  .literal 43205 0,.add 0 43200 43205,.add 15 43201 43205,.add 17 43202 43205]

def blockLengths : List ℕ := [(program assignments).length,
  NLAExactPivotDeterminantDraft.determinantProgram.length,
  NLAReferenceCauchyPencilDeterminantStore.storeProgram.length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ→Program
  | 0 => call 0 1 (program assignments)
  | 1 => call 1 2 NLAExactPivotDeterminantDraft.determinantProgram
  | 2 => call 2 3 NLAReferenceCauchyPencilDeterminantStore.storeProgram
  | _ => [.halt]

def nodeProgram : Program := (List.range 4).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 4).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 4).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<4) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem node_split (b : ℕ) (hb : b<4) :
    nodeProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [nodeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<4) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem node_at_call (b next : ℕ) (kernel : Program) (hb : b<4)
    (hBlock : block b=call b next kernel) :
    nodeProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [node_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<4)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute nodeProgram (ticks+1) initial=some (callResult b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length start=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks start result he
  rw [←node_at_call b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←node_at_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length b hb] using
    NLAToomDFSController.copy_self_execute nodeProgram (relocateState (beforeBlocks b).length result)
      (address next) hFetch

theorem node_halted (s : MachineState) (hp : s.pc=address 3) : Halted nodeProgram s := by
  change nodeProgram[s.pc]?=some .halt
  rw [hp,node_split 3 (by decide),←beforeBlocks_length 3 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 3) (afterBlocks 3) .halt

end NLAReferenceCauchyPencilDeterminantNode
