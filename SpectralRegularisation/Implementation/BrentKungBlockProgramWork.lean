module

public import SpectralRegularisation.Implementation.ExternalUniformMatrixBackendWork
public import SpectralRegularisation.Implementation.PaddedRectangularGatherWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section

/-! One fixed controller for a k-by-e times e-by-k product.  Each rank chunk
is gathered into two actual padded k-by-k arrays, multiplied by the checked
square backend, and accumulated into ordinary output words.  This file only
defines control and proves local control traces; the loop invariant and cost
theorem are separate obligations.  The backend is fixed before runtime. -/

noncomputable section
namespace NLABrentKungBlockProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend

/-- Includes the square backend's literal table, padded arena and local stack.
The coarse quadratic bound will be derived from its public exact layout. -/
def arenaCoefficient (backend : UniformBackend) : ℕ :=
  11+3*backend.rank*backend.radix*backend.radix+16*backend.radix*backend.radix

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 9000 0 7,.add 9001 1 7,.add 9002 15 7,
  .add 9003 16 7,.add 9004 17 7,.add 9005 18 7]

def layoutAssignments (backend : UniformBackend) : List Assignment := [
  .literal 9010 2,.mul 9011 9000 9000,.mul 9012 9011 9010,
  .add 9013 9005 9012,.add 9014 9013 9012,.add 9015 9014 9012,
  .literal 9016 0,.literal 9017 1,.literal 9018 0,
  .literal 9021 (arenaCoefficient backend),.mul 9022 9021 9011,.add 9020 9005 9022,
  .add 0 9012 7,.add 16 9005 7]

def leftGatherAssignments : List Assignment := [
  .literal 7 0,.add 0 9000 7,.add 15 9002 7,.add 16 9013 7,
  .add 20 9000 7,.add 21 9001 7,.literal 22 0,.add 23 9016 7,
  .add 24 9000 7,.add 25 9000 7,.literal 26 0,.literal 27 0]

def rightGatherAssignments : List Assignment := [
  .literal 7 0,.add 0 9000 7,.add 15 9003 7,.add 16 9014 7,
  .add 20 9001 7,.add 21 9000 7,.add 22 9016 7,.literal 23 0,
  .add 24 9000 7,.add 25 9000 7,.literal 26 0,.literal 27 0]

def productAssignments : List Assignment := [
  .literal 7 0,.add 1004 9000 7,.add 1005 9013 7,.add 1006 9014 7,.add 1007 9015 7]

def accumulateAssignments : List Assignment := [
  .literal 7 0,.add 0 9011 7,.add 16 9015 7,.add 17 9005 7]

def unitProgram : Program := [.literal 8 1 1,.literal 9 0 2,.halt]

def advanceAssignments : List Assignment := [.add 9016 9016 9000,.add 9018 9018 9017]

def copyAssignments : List Assignment := [
  .literal 7 0,.add 0 9011 7,.add 16 9005 7,.add 17 9004 7,.literal 20 1]

def returnAssignments : List Assignment := [
  .literal 7 0,.add 0 9000 7,.add 1 9001 7,.add 16 9004 7]

def blockLengths (backend : UniformBackend) : List ℕ := [
  (program cacheAssignments).length,(program (layoutAssignments backend)).length,
  NLAZeroWordArray.zeroProgram.length,1,(program leftGatherAssignments).length,
  NLARectangularTileMachine.tileProgram.length,(program rightGatherAssignments).length,
  NLARectangularTileMachine.tileProgram.length,(program productAssignments).length,backend.program.length,
  (program accumulateAssignments).length,unitProgram.length,NLAToomWeightedAccumulate.accumulateProgram.length,
  (program advanceAssignments).length,(program copyAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (program returnAssignments).length,1]

def address (backend : UniformBackend) (b : ℕ) : ℕ := ((blockLengths backend).take b).sum

def call (backend : UniformBackend) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address backend b) (.copy 0 0 (address backend next)))

def block (backend : UniformBackend) : ℕ → Program
  | 0 => call backend 0 1 (program cacheAssignments)
  | 1 => call backend 1 2 (program (layoutAssignments backend))
  | 2 => call backend 2 3 NLAZeroWordArray.zeroProgram
  | 3 => [.indexBranchLT 9016 9001 (address backend 4) (address backend 14)]
  | 4 => call backend 4 5 (program leftGatherAssignments)
  | 5 => call backend 5 6 NLARectangularTileMachine.tileProgram
  | 6 => call backend 6 7 (program rightGatherAssignments)
  | 7 => call backend 7 8 NLARectangularTileMachine.tileProgram
  | 8 => call backend 8 9 (program productAssignments)
  | 9 => call backend 9 10 backend.program
  | 10 => call backend 10 11 (program accumulateAssignments)
  | 11 => call backend 11 12 unitProgram
  | 12 => call backend 12 13 NLAToomWeightedAccumulate.accumulateProgram
  | 13 => call backend 13 3 (program advanceAssignments)
  | 14 => call backend 14 15 (program copyAssignments)
  | 15 => call backend 15 16 NLAToomStridedGather.gatherProgram
  | 16 => call backend 16 17 (program returnAssignments)
  | _ => [.halt]

def rootProgram (backend : UniformBackend) : Program := (List.range 18).flatMap (block backend)

def beforeBlocks (backend : UniformBackend) (b : ℕ) : Program :=
  ((List.range 18).take b).flatMap (block backend)

def afterBlocks (backend : UniformBackend) (b : ℕ) : Program :=
  ((List.range 18).drop (b+1)).flatMap (block backend)

theorem block_length (backend : UniformBackend) (b : ℕ) (hb : b<18) :
    (block backend b).length=(blockLengths backend).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (backend : UniformBackend) (b : ℕ) (hb : b<18) :
    rootProgram backend=beforeBlocks backend b++block backend b++afterBlocks backend b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (b : ℕ) (hb : b<18) :
    (beforeBlocks backend b).length=address backend b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (b next : ℕ) (kernel : Program) (hb : b<18)
    (hBlock : block backend b=call backend b next kernel) :
    rootProgram backend=embedProgram (beforeBlocks backend b) kernel (afterBlocks backend b)
      (.copy 0 0 (address backend next)) := by
  rw [root_split backend b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length backend b hb]

def callResult (backend : UniformBackend) (b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address backend b) result with pc := address backend next}

theorem execute_call (backend : UniformBackend) (b next : ℕ) (kernel : Program) (hb : b<18)
    (hBlock : block backend b=call backend b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address backend b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rootProgram backend) (ticks+1) initial=some (callResult backend b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks backend b).length source=initial := by
    rw [beforeBlocks_length backend b hb]
    change {initial with pc := address backend b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks backend b) kernel (afterBlocks backend b)
    (.copy 0 0 (address backend next)) ticks source result he
  rw [←root_at_call backend b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks backend b) kernel (afterBlocks backend b)
    (.copy 0 0 (address backend next)) result hh
  rw [←root_at_call backend b next kernel hb hBlock] at hFetch
  change (rootProgram backend)[(beforeBlocks backend b).length+result.pc]?=
    some (.copy 0 0 (address backend next)) at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch,callResult,Function.update_eq_self,relocateState]

theorem guard_execute (backend : UniformBackend) (s : MachineState)
    (hpc : s.pc=address backend 3) :
    execute (rootProgram backend) 1 s=some {s with pc :=
      if (s.indices 9016 < s.indices 9001) then address backend 4 else address backend 14} := by
  have hf : (rootProgram backend)[s.pc]?=
      some (.indexBranchLT 9016 9001 (address backend 4) (address backend 14)) := by
    rw [hpc,root_split backend 3 (by decide),←beforeBlocks_length backend 3 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks backend 3) (afterBlocks backend 3) _
  simp [execute,step,hf]

theorem root_halted (backend : UniformBackend) (s : MachineState)
    (hpc : s.pc=address backend 17) : Halted (rootProgram backend) s := by
  change (rootProgram backend)[s.pc]?=some .halt
  rw [hpc,root_split backend 17 (by decide),←beforeBlocks_length backend 17 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks backend 17) (afterBlocks backend 17) .halt

end NLABrentKungBlockProgram
