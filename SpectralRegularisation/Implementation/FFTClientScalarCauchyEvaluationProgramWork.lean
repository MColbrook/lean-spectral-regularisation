module

/- Attributed higher-client port of ScalarCauchyEvaluationProgramWork; original guarded
source SHA256 f0aa8c330d7e95f208036609827c7244958e67f6fa00bd01e6afa0c51c2bad28. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorCallerWork
public import SpectralRegularisation.Implementation.ScalarCauchyExternalNodesWork
public import SpectralRegularisation.Implementation.FFTClientMultipointAllocationResultWork
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 42320 0,.add 42300 42100 42320,.add 42301 42101 42320,
  .add 42302 42102 42320,.add 42303 42103 42320,.add 42304 42104 42320]

def nodeAssignments (k : ℕ) : List Assignment := [
  .literal 42321 1,.literal 42322 2,.literal 42323 (134*k+24),
  .add 42310 3114 42320,.add 42311 3115 42320,.add 42312 3116 42320,.add 42313 3120 42320,
  .add 42314 42300 42321,.mul 42315 42322 42314,.add 42316 42313 42315,
  .add 0 42314 42320,.add 16 42313 42320]

def numeratorAssignments : List Assignment := [
  .add 0 42310 42320,.add 1 42314 42320,.add 15 42312 42320,
  .add 16 42313 42320,.add 17 42316 42320]

def denominatorAssignments : List Assignment := [
  .add 42317 2636 42320,.add 42326 42310 2605,.add 42326 42326 42322,
  .mul 42326 42323 42326,.add 42318 2616 42326,
  .add 0 42310 42320,.add 1 42314 42320,.add 15 42311 42320,
  .add 16 42313 42320,.add 17 42318 42320]

def quotientAssignments : List Assignment := [
  .add 42319 2636 42320,.add 42326 42310 2605,.add 42326 42326 42322,
  .mul 42326 42323 42326,.add 42324 2616 42326,
  .add 0 42314 42320,.add 15 42317 42320,.add 16 42319 42320,.add 17 42324 42320]

def returnAssignments : List Assignment := [
  .mul 42325 42322 42314,.add 0 42314 42320,.add 16 42324 42320,.add 17 42324 42325]

def blockLengths (k : ℕ) : List ℕ := [(program cacheAssignments).length,
  (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k).length,(program (nodeAssignments k)).length,
  NLAScalarCauchyExternalNodeTable.nodeProgram.length,(program numeratorAssignments).length,
  (NLAFFTClientPolynomialMultipointProgram.rootProgram k).length,(program denominatorAssignments).length,
  (NLAFFTClientPolynomialMultipointProgram.rootProgram k).length,(program quotientAssignments).length,
  NLAComplexQuotientArrayProgram.arrayProgram.length,(program returnAssignments).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ→Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k)
  | 2 => call k 2 3 (program (nodeAssignments k))
  | 3 => call k 3 4 NLAScalarCauchyExternalNodeTable.nodeProgram
  | 4 => call k 4 5 (program numeratorAssignments)
  | 5 => call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k)
  | 6 => call k 6 7 (program denominatorAssignments)
  | 7 => call k 7 8 (NLAFFTClientPolynomialMultipointProgram.rootProgram k)
  | 8 => call k 8 9 (program quotientAssignments)
  | 9 => call k 9 10 NLAComplexQuotientArrayProgram.arrayProgram
  | 10 => call k 10 11 (program returnAssignments)
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 12).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 12).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b<12) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b < 12) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 12) : (beforeBlocks k b).length=address k b := by
  have hLengths : (List.range 12).map (fun i => (block k i).length)=blockLengths k := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 12)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 12)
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

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 11) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 11 (by decide),←beforeBlocks_length k 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 11) (afterBlocks k 11) .halt

end NLAFFTClientScalarCauchyEvaluationProgram
