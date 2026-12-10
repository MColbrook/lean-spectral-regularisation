module

public import SpectralRegularisation.Implementation.BrentKungTraceMatrixAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

def familyAssignments : List Assignment := [.literal 7 0,.add 10000 11000 7,
  .add 10001 11001 7,.add 10002 11002 7,.add 10003 11003 7]

def matrixAssignments : List Assignment := [.literal 7 0,
  .add 11020 1 7,.add 11022 16 7,.add 11023 17 7,.add 11024 18 7,.add 11025 19 7,
  .add 0 11020 7,.add 1 11000 7,.add 15 11023 7,.add 16 11022 7,.add 17 11024 7,.add 18 11025 7]

def returnAssignments : List Assignment := [.literal 7 0,.add 11026 9020 7,
  .add 0 11000 7,.add 1 11020 7,.add 16 11024 7,.add 17 11026 7]

def blockLengths (backend : UniformBackend) (radix : ℕ) : List ℕ := [
  (program familyAssignments).length,(NLABrentKungPowerFamiliesProgram.familiesProgram radix).length,
  (program matrixAssignments).length,(NLABrentKungBlockProgram.rootProgram backend).length,
  (program returnAssignments).length,1]

def address (backend : UniformBackend) (radix b : ℕ) : ℕ := ((blockLengths backend radix).take b).sum

def call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address backend radix b) (.copy 0 0 (address backend radix next)))

def block (backend : UniformBackend) (radix : ℕ) : ℕ → Program
  | 0 => call backend radix 0 1 (program familyAssignments)
  | 1 => call backend radix 1 2 (NLABrentKungPowerFamiliesProgram.familiesProgram radix)
  | 2 => call backend radix 2 3 (program matrixAssignments)
  | 3 => call backend radix 3 4 (NLABrentKungBlockProgram.rootProgram backend)
  | 4 => call backend radix 4 5 (program returnAssignments)
  | _ => [.halt]

def traceProgram (backend : UniformBackend) (radix : ℕ) : Program := (List.range 6).flatMap (block backend radix)

def beforeBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
  ((List.range 6).take b).flatMap (block backend radix)

def afterBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
  ((List.range 6).drop (b+1)).flatMap (block backend radix)

def callResult (backend : UniformBackend) (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address backend radix b) s) (address backend radix next)

def prepared (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult backend radix b next (run args {s with pc:=0})

def traceClock (backend : UniformBackend) (radix e : ℕ) : ℝ :=
  (NLABrentKungPowerFamiliesProgram.familiesClock radix e:ℝ)+
  NLABrentKungBlockExecution.blockClock backend (NLABrentKungPowerFamiliesProgram.side e) e+28

theorem block_length (backend : UniformBackend) (radix b : ℕ) (hb : b<6) :
    (block backend radix b).length=(blockLengths backend radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (backend : UniformBackend) (radix b : ℕ) (hb : b<6) :
    traceProgram backend radix=beforeBlocks backend radix b++block backend radix b++afterBlocks backend radix b := by
  interval_cases b <;> simp [traceProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (radix b : ℕ) (hb : b<6) :
    (beforeBlocks backend radix b).length=address backend radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block backend radix b=call backend radix b next kernel) :
    traceProgram backend radix=embedProgram (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
      (.copy 0 0 (address backend radix next)) := by
  rw [root_split backend radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length backend radix b hb]

theorem execute_call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block backend radix b=call backend radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address backend radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (traceProgram backend radix) (ticks+1) initial=some (callResult backend radix b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks backend radix b).length source=initial := by
    rw [beforeBlocks_length backend radix b hb]
    change {initial with pc := address backend radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
    (.copy 0 0 (address backend radix next)) ticks source result he
  rw [←root_at_call backend radix b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
    (.copy 0 0 (address backend radix next)) result hh
  rw [←root_at_call backend radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length backend radix b hb] using
    NLAToomDFSController.copy_self_execute (traceProgram backend radix)
      (relocateState (beforeBlocks backend radix b).length result) (address backend radix next) hFetch

theorem root_halted (backend : UniformBackend) (radix : ℕ) (s : MachineState) (hpc : s.pc=address backend radix 5) :
    Halted (traceProgram backend radix) s := by
  change (traceProgram backend radix)[s.pc]?=some .halt
  rw [hpc,root_split backend radix 5 (by decide),←beforeBlocks_length backend radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks backend radix 5) (afterBlocks backend radix 5) .halt

end NLABrentKungTraceProgram
