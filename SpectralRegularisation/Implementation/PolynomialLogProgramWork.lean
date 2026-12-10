module

/- One fixed logarithm-prefix controller. It computes reciprocal capacity,
   derivative, padded derivative, product and integration from ordinary input.
   The arbitrary-caller copy-self continuation is charged at every call. -/
public import SpectralRegularisation.Implementation.PolynomialIntegrationProgramWork
public import SpectralRegularisation.Implementation.PolynomialDerivativeProgramWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.TruncatedReciprocalMachineWork
public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 4500 0 7,.add 4501 1 7,.add 4502 15 7,.add 4503 16 7,.add 4504 17 7,
  .add 1041 4500 7,.add 1042 4501 7,.add 1040 4502 7,.add 1026 4504 7]

def derivativeAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 4510 1024 7,.literal 4511 2,.literal 4512 (67*k+10),
  .mul 4513 4510 4512,.add 4514 4504 4513,
  .add 0 4510 7,.add 15 4504 7,.add 16 4514 7]

def padAssignments : List Assignment := [
  .literal 7 0,.mul 4516 4510 4511,.add 4517 4514 4516,
  .add 1 0 7,.add 0 4510 7,.add 16 4514 7,.add 17 4517 7]

def productAssignments : List Assignment := [
  .literal 7 0,.add 4519 4517 4516,.add 4520 4504 4516,.mul 4521 4511 4516,
  .add 0 4510 7,.add 1 4510 7,.add 15 4520 7,.add 16 4517 7,
  .add 17 4519 7,.add 18 4519 4521]

def integrationAssignments : List Assignment := [
  .literal 7 0,.literal 4522 1,.sub 0 4501 4522,.add 15 4519 7,.add 16 4503 7]

def blockLengths (k : ℕ) : List ℕ := [(program cacheAssignments).length,
  (NLATruncatedReciprocalMachine.reciprocalProgram (NLAToomRootProgram.rootProgram k)).length,
  (program (derivativeAssignments k)).length,NLAPolynomialDerivativeMachine.derivativeProgram.length,
  (program padAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program productAssignments).length,(NLAToomRootProgram.rootProgram k).length,
  (program integrationAssignments).length,NLAPolynomialIntegrationMachine.integrationProgram.length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ→Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLATruncatedReciprocalMachine.reciprocalProgram (NLAToomRootProgram.rootProgram k))
  | 2 => call k 2 3 (program (derivativeAssignments k))
  | 3 => call k 3 4 NLAPolynomialDerivativeMachine.derivativeProgram
  | 4 => call k 4 5 (program padAssignments)
  | 5 => call k 5 6 NLAPolynomialPadCopy.padCopyProgram
  | 6 => call k 6 7 (program productAssignments)
  | 7 => call k 7 8 (NLAToomRootProgram.rootProgram k)
  | 8 => call k 8 9 (program integrationAssignments)
  | 9 => call k 9 10 NLAPolynomialIntegrationMachine.integrationProgram
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 11).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 11).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b<11) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b<11) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<11) : (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<11)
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

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 10) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 10 (by decide),←beforeBlocks_length k 10 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 10) (afterBlocks k 10) .halt

end NLAPolynomialLogProgram
