module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowArenaWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs3100=e,3101=rows,3102=q-table,3103=M,3104=output-table,3105=workspace. -/
def initialAssignments (radix : ℕ) : List Assignment := [
  .literal 7 0,.literal 3130 0,.literal 3131 1,.literal 3132 2,
  .mul 3133 3100 3132,.add 3134 3102 7,.add 3135 3104 7,
  .add 3136 3100 3131,.literal 3137 (737*radix+104),
  .mul 3140 3136 3137,.add 3140 3105 3140]

def rowAssignments : List Assignment := [
  .literal 7 0,.add 3000 3100 7,.add 3001 3134 7,.add 3002 3103 7,
  .add 3003 3135 7,.add 3004 3105 7]

def advanceAssignments : List Assignment := [
  .literal 7 0,.add 3130 3130 3131,.add 3134 3134 3133,.add 3135 3135 3133]

def returnAssignments : List Assignment := [
  .literal 7 0,.add 0 3100 7,.add 1 3101 7,.add 16 3104 7,.add 17 3140 7]

def blockLengths (radix : ℕ) : List ℕ := [
  (program (initialAssignments radix)).length,1,(program rowAssignments).length,
  (NLABrentKungRawLaurentRowProgram.rawRowProgram radix).length,
  (program advanceAssignments).length,(program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program (initialAssignments radix))
  | 1 => [.indexBranchLT 3130 3101 (address radix 2) (address radix 5)]
  | 2 => call radix 2 3 (program rowAssignments)
  | 3 => call radix 3 4 (NLABrentKungRawLaurentRowProgram.rawRowProgram radix)
  | 4 => call radix 4 1 (program advanceAssignments)
  | 5 => call radix 5 6 (program returnAssignments)
  | _ => [.halt]

def rowTableProgram (radix : ℕ) : Program := (List.range 7).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 7).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})

def guardState (radix : ℕ) (s : MachineState) : MachineState :=
  {s with pc := if s.indices 3130<s.indices 3101 then address radix 2 else address radix 5}

def tableWords (e rows : ℕ) : ℕ := 2*e*rows

def tableClock (radix e rows : ℕ) : ℕ :=
  rows*(NLABrentKungRawLaurentRowProgram.rawRowClock radix e+14)+24

theorem block_length (radix b : ℕ) (hb : b<7) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<7) :
    rowTableProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [rowTableProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<7) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block radix b=call radix b next kernel) :
    rowTableProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rowTableProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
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
    NLAToomDFSController.copy_self_execute (rowTableProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem guard_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 1) :
    execute (rowTableProgram radix) 1 s=some (guardState radix s) := by
  have hFetch : (rowTableProgram radix)[address radix 1]?=
      some (.indexBranchLT 3130 3101 (address radix 2) (address radix 5)) := by
    rw [root_split radix 1 (by decide),←beforeBlocks_length radix 1 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks radix 1) (afterBlocks radix 1)
        (.indexBranchLT 3130 3101 (address radix 2) (address radix 5))
  simp [execute,step,hpc,hFetch,guardState]

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 6) :
    Halted (rowTableProgram radix) s := by
  change (rowTableProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 6 (by decide),←beforeBlocks_length radix 6 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 6) (afterBlocks radix 6) .halt

end NLABrentKungLaurentTableProgram
