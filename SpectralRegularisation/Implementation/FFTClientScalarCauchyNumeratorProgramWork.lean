module

/- Attributed higher-client port of ScalarCauchyNumeratorProgramWork; original guarded
source SHA256 c333570f687ec9431dca274aed939bc8b629c2abf4b8521e6f5274e8d38d95f5. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.ComplexProductArrayWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.ScalarCauchyNumeratorAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyNumeratorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def productAssignments : List Assignment := [
  .literal 7 0,.add 0 42100 7,.add 15 42102 7,.add 16 42103 7,.add 17 42104 7]

def treeAssignments : List Assignment := [
  .literal 7 0,.literal 42105 2,.mul 42106 42105 42100,
  .add 0 42100 7,.add 15 42101 7,.add 16 42104 7,.add 17 42104 42106]

def blockLengths (k : ℕ) : List ℕ := [(program productAssignments).length,
  NLAComplexProductArrayProgram.arrayProgram.length,(program treeAssignments).length,
  (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ→Program
  | 0 => call k 0 1 (program productAssignments)
  | 1 => call k 1 2 NLAComplexProductArrayProgram.arrayProgram
  | 2 => call k 2 3 (program treeAssignments)
  | 3 => call k 3 4 (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k)
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 5).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 5).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 5).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b<5) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b < 5) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 5) : (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 5)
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

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 4) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 4 (by decide),←beforeBlocks_length k 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 4) (afterBlocks k 4) .halt

end NLAFFTClientScalarCauchyNumeratorProgram
