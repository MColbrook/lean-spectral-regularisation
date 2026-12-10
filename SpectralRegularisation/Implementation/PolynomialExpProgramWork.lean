module

/- One fixed ordinary-memory exponential controller. Runtime capacity and
   every reciprocal/logarithm/product are computed, and every return is an
   executed copy-self instruction. This file defines control, not its final
   loop correctness or clock bound. -/
public import SpectralRegularisation.Implementation.PolynomialLogRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialConstantIncrementWork
public import SpectralRegularisation.Implementation.NewtonCorrectionMachineWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAPolynomialExpProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 5000 0 7,.add 5001 1 7,.add 5002 15 7,.add 5003 16 7,.add 5004 17 7]

def maximumProgram : Program := [
  .indexBranchLT 5000 5001 1 3,.indexAdd 105 5001 7 2,.halt,.indexAdd 105 5000 7 2]

def layoutAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 5010 103 7,.add 5011 100 7,.literal 5012 2,.mul 5013 5010 5012,
  .add 5014 5004 5013,.add 5015 5014 5013,.add 5016 5015 5013,
  .literal 5021 (67*k+10),.mul 5022 5010 5021,.add 5017 5004 5022,
  .literal 5021 (201*k+28),.mul 5022 5010 5021,.add 5018 5004 5022,
  .literal 5019 0,.literal 5020 1,.add 0 5010 7,.add 1 5000 7,.add 16 5002 7,.add 17 5004 7]

def zeroAssignments : List Assignment := [.literal 7 0,.add 0 5013 7,.add 16 5014 7]
def firstIncrementAssignments : List Assignment := [.literal 7 0,.add 15 5014 7]
def logAssignments : List Assignment := [
  .literal 7 0,.add 0 5010 7,.add 1 5010 7,.add 15 5014 7,.add 16 5015 7,.add 17 5017 7]
def axpyAssignments : List Assignment := [.literal 7 0,.add 0 5010 7,.add 16 5004 7,.add 17 5015 7]
def negativeProgram : Program := [.literal 8 (-1) 1,.literal 9 0 2,.halt]
def correctionIncrementAssignments : List Assignment := [.literal 7 0,.add 15 5015 7]
def correctionAssignments : List Assignment := [.literal 7 0,.add 0 5010 7,.add 15 5015 7]
def productAssignments : List Assignment := [
  .literal 7 0,.add 0 5010 7,.add 1 5010 7,.add 15 5014 7,.add 16 5015 7,.add 17 5016 7,
  .add 5022 5013 5013,.add 18 5016 5022]
def padAssignments : List Assignment := [
  .literal 7 0,.add 0 5010 7,.add 1 5010 7,.add 16 5016 7,.add 17 5014 7]
def advanceAssignments : List Assignment := [.add 5019 5019 5020]
def finalPadAssignments : List Assignment := [
  .literal 7 0,.add 0 5001 7,.add 1 5001 7,.add 16 5014 7,.add 17 5003 7]
def returnAssignments : List Assignment := [.literal 7 0,.add 0 5001 7,.add 16 5003 7]

def blockLengths (k : ℕ) : List ℕ := [
  (program cacheAssignments).length,maximumProgram.length,NLANaturalCeilLog.ceilLogProgram.length,
  (program (layoutAssignments k)).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program zeroAssignments).length,NLAZeroWordArray.zeroProgram.length,
  (program firstIncrementAssignments).length,NLAPolynomialConstantIncrement.incrementProgram.length,1,
  (program logAssignments).length,(NLAPolynomialLogProgram.rootProgram k).length,
  (program axpyAssignments).length,negativeProgram.length,NLAToomWeightedAccumulate.accumulateProgram.length,
  (program correctionIncrementAssignments).length,NLAPolynomialConstantIncrement.incrementProgram.length,
  (program correctionAssignments).length,NLANewtonCorrectionMachine.correctionProgram.length,
  (program productAssignments).length,(NLAToomRootProgram.rootProgram k).length,
  (program padAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program advanceAssignments).length,(program finalPadAssignments).length,
  NLAPolynomialPadCopy.padCopyProgram.length,(program returnAssignments).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 maximumProgram
  | 2 => call k 2 3 NLANaturalCeilLog.ceilLogProgram
  | 3 => call k 3 4 (program (layoutAssignments k))
  | 4 => call k 4 5 NLAPolynomialPadCopy.padCopyProgram
  | 5 => call k 5 6 (program zeroAssignments)
  | 6 => call k 6 7 NLAZeroWordArray.zeroProgram
  | 7 => call k 7 8 (program firstIncrementAssignments)
  | 8 => call k 8 9 NLAPolynomialConstantIncrement.incrementProgram
  | 9 => [.indexBranchLT 5019 5011 (address k 10) (address k 24)]
  | 10 => call k 10 11 (program logAssignments)
  | 11 => call k 11 12 (NLAPolynomialLogProgram.rootProgram k)
  | 12 => call k 12 13 (program axpyAssignments)
  | 13 => call k 13 14 negativeProgram
  | 14 => call k 14 15 NLAToomWeightedAccumulate.accumulateProgram
  | 15 => call k 15 16 (program correctionIncrementAssignments)
  | 16 => call k 16 17 NLAPolynomialConstantIncrement.incrementProgram
  | 17 => call k 17 18 (program correctionAssignments)
  | 18 => call k 18 19 NLANewtonCorrectionMachine.correctionProgram
  | 19 => call k 19 20 (program productAssignments)
  | 20 => call k 20 21 (NLAToomRootProgram.rootProgram k)
  | 21 => call k 21 22 (program padAssignments)
  | 22 => call k 22 23 NLAPolynomialPadCopy.padCopyProgram
  | 23 => call k 23 9 (program advanceAssignments)
  | 24 => call k 24 25 (program finalPadAssignments)
  | 25 => call k 25 26 NLAPolynomialPadCopy.padCopyProgram
  | 26 => call k 26 27 (program returnAssignments)
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 28).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 28).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 28).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b<28) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b<28) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<28) : (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b<28)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<28)
    (hBlock : block k b=call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rootProgram k) (ticks+1) initial=some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source=initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks source result he
  rw [←root_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←root_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (rootProgram k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

theorem guard_execution (k : ℕ) (s : MachineState) (hpc : s.pc=address k 9) :
    execute (rootProgram k) 1 s=some {s with pc :=
      if (s.indices 5019 < s.indices 5011) then address k 10 else address k 24} := by
  have hf : (rootProgram k)[s.pc]?=some (.indexBranchLT 5019 5011 (address k 10) (address k 24)) := by
    rw [hpc,root_split k 9 (by decide),←beforeBlocks_length k 9 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks k 9) (afterBlocks k 9) _
  simp [execute,step,hf]

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 27) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 27 (by decide),←beforeBlocks_length k 27 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 27) (afterBlocks k 27) .halt

end NLAPolynomialExpProgram
