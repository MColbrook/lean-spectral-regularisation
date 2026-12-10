module

public import SpectralRegularisation.Implementation.PolynomialRemainderNodeBoundsWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork

@[expose] public section

/-! One fixed actual product-then-monic-remainder controller. It reuses the
already checked ordinary remainder/pad node, rather than asking for a remainder
table. Whole execution and its bound are proved in the following client file. -/

noncomputable section
namespace NLABrentKungModularProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def productCount (e : ℕ) : ℕ := 2*e-1
def divisionBase (k e B : ℕ) : ℕ := B+4*e+NLAToomRootExecution.scratchWords k e
def workspaceEnd (k e B : ℕ) : ℕ := B+(335*k+52)*e

/-- Input slots2500=e,2501/2502=operands,2503=monic modulus,
2504=output and2505=workspace. All ordinary source/output spans precede B. -/
def productAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.literal 2520 1,.literal 2521 2,.literal 2522 4,
  .mul 2523 2500 2521,.sub 2524 2523 2520,.add 2525 2500 2520,
  .mul 2526 2500 2522,.literal 2527 (67*k),.mul 2528 2500 2527,
  .add 2529 2505 2526,.add 2530 2529 2528,
  .literal 2531 (335*k+52),.mul 2540 2500 2531,.add 2540 2505 2540,
  .add 0 2500 7,.add 1 2500 7,.add 15 2501 7,.add 16 2502 7,
  .add 17 2505 7,.add 18 2529 7]

def remainderAssignments : List Assignment := [
  .literal 7 0,.add 2300 2524 7,.add 2301 2525 7,.add 2302 2505 7,
  .add 2303 2503 7,.add 2304 2530 7,.add 2305 2500 7,.add 2306 2504 7]

def returnAssignments : List Assignment := [.literal 7 0,.add 0 2500 7,.add 16 2504 7]

def blockLengths (k : ℕ) : List ℕ := [
  (program (productAssignments k)).length,(NLAToomRootProgram.rootProgram k).length,
  (program remainderAssignments).length,(NLAPolynomialRemainderNodeProgram.nodeProgram k).length,
  (program returnAssignments).length,1]
def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))
def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program (productAssignments k))
  | 1 => call k 1 2 (NLAToomRootProgram.rootProgram k)
  | 2 => call k 2 3 (program remainderAssignments)
  | 3 => call k 3 4 (NLAPolynomialRemainderNodeProgram.nodeProgram k)
  | 4 => call k 4 5 (program returnAssignments)
  | _ => [.halt]
def modularProductProgram (k : ℕ) : Program := (List.range 6).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 6).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block k)
def callResult (k b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) s) (address k next)
def prepared (k b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run args {s with pc := 0})

def productClock (k e : ℕ) : ℕ := NLAToomRootExecution.rootClock k e+
  NLAPolynomialRemainderNodeCalls.divisionClock k (productCount e) (e+1) e+
    19*e+54+(productAssignments k).length+remainderAssignments.length+returnAssignments.length

theorem block_length (k b : ℕ) (hb : b < 6) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (k b : ℕ) (hb : b < 6) :
    modularProductProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [modularProductProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 6) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 6)
    (hBlock : block k b=call k b next kernel) :
    modularProductProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 6)
    (hBlock : block k b=call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address k b) (steps : ℕ)
    (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (modularProductProgram k) (steps+1) initial=some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source=initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  rw [←root_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←root_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (modularProductProgram k)
      (relocateState (beforeBlocks k b).length result) (address k next) hFetch

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 5) :
    Halted (modularProductProgram k) s := by
  change (modularProductProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5) .halt

end NLABrentKungModularProductProgram
