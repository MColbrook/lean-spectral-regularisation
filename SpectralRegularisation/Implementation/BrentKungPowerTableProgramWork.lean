module

public import SpectralRegularisation.Implementation.BrentKungModularProductCallerWork
public import SpectralRegularisation.Implementation.BrentKungPowerTableAlgebraWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section

/-! A fixed controller constructs rows0,...,steps of modular powers. The
initial coefficient1 is an executed literal/write after actual array clearing.
The runtime loop has one shared modular-product callsite and no power opcode. -/

noncomputable section
namespace NLABrentKungPowerTableProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs2600=e,2601=steps,2602=s,2603=M,2604=table,2605=workspace. -/
def initialAssignments (radix : ℕ) : List Assignment := [
  .literal 7 0,.literal 2700 1,.literal 2701 0,.literal 2702 2,
  .mul 2703 2600 2702,.add 2704 2604 7,.add 2705 2704 2703,
  .add 2706 2601 2700,.mul 2707 2706 2703,
  .literal 2708 (335*radix+52),.mul 2740 2600 2708,.add 2740 2605 2740,
  .add 0 2707 7,.add 16 2604 7]
def oneAssignments : List Assignment := [.literal 7 0,.add 15 2604 7]
def oneProgram : Program := [.literal 0 1 1,.write 15 0 2,.halt]
def productAssignments : List Assignment := [
  .literal 7 0,.add 2500 2600 7,.add 2501 2704 7,.add 2502 2602 7,
  .add 2503 2603 7,.add 2504 2705 7,.add 2505 2605 7]
def advanceAssignments : List Assignment := [
  .literal 7 0,.add 2701 2701 2700,.add 2704 2705 7,.add 2705 2704 2703]
def returnAssignments : List Assignment := [
  .literal 7 0,.add 0 2600 7,.add 1 2706 7,.add 16 2604 7,.add 17 2704 7]

def blockLengths (radix : ℕ) : List ℕ := [
  (program (initialAssignments radix)).length,NLAZeroWordArray.zeroProgram.length,
  (program oneAssignments).length,oneProgram.length,1,(program productAssignments).length,
  (NLABrentKungModularProductProgram.modularProductProgram radix).length,
  (program advanceAssignments).length,(program returnAssignments).length,1]
def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program (initialAssignments radix))
  | 1 => call radix 1 2 NLAZeroWordArray.zeroProgram
  | 2 => call radix 2 3 (program oneAssignments)
  | 3 => call radix 3 4 oneProgram
  | 4 => [.indexBranchLT 2701 2601 (address radix 5) (address radix 8)]
  | 5 => call radix 5 6 (program productAssignments)
  | 6 => call radix 6 7 (NLABrentKungModularProductProgram.modularProductProgram radix)
  | 7 => call radix 7 4 (program advanceAssignments)
  | 8 => call radix 8 9 (program returnAssignments)
  | _ => [.halt]
def powerTableProgram (radix : ℕ) : Program := (List.range 10).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 10).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})
def guardState (radix : ℕ) (s : MachineState) : MachineState :=
  {s with pc := if s.indices 2701<s.indices 2601 then address radix 5 else address radix 8}

def tableWords (e steps : ℕ) : ℕ := 2*e*(steps+1)
def tableClock (radix e steps : ℕ) : ℕ :=
  steps*(NLABrentKungModularProductProgram.productClock radix e+15)+4*tableWords e steps+34

theorem block_length (radix b : ℕ) (hb : b < 10) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,oneProgram,NLAZeroWordArray.zeroProgram_length]

theorem root_split (radix b : ℕ) (hb : b < 10) :
    powerTableProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [powerTableProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 10) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b=call radix b next kernel) :
    powerTableProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (powerTableProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b hb]
    change {initial with pc := address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks source result he
  rw [←root_at_call radix b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←root_at_call radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length radix b hb] using
    NLAToomDFSController.copy_self_execute (powerTableProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem guard_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 4) :
    execute (powerTableProgram radix) 1 s=some (guardState radix s) := by
  have hFetch : (powerTableProgram radix)[address radix 4]?=
      some (.indexBranchLT 2701 2601 (address radix 5) (address radix 8)) := by
    rw [root_split radix 4 (by decide),←beforeBlocks_length radix 4 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks radix 4) (afterBlocks radix 4)
        (.indexBranchLT 2701 2601 (address radix 5) (address radix 8))
  simp [execute,step,hpc,hFetch,guardState]

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 9) :
    Halted (powerTableProgram radix) s := by
  change (powerTableProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 9 (by decide),←beforeBlocks_length radix 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 9) (afterBlocks radix 9) .halt

end NLABrentKungPowerTableProgram
