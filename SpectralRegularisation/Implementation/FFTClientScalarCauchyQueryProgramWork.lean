module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryProgramWork;
original source SHA256 29d4e7da19f13a2f7a1da5c5316a9f9e8907a681ebe12dbd4fec808e772b8e5b.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorCallerWork
public import SpectralRegularisation.Implementation.FFTClientMultipointAllocationResultWork
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 42320 0,.add 42300 42100 42320,.add 42301 42101 42320,
  .add 42302 42102 42320,.add 42303 42103 42320,.add 42304 42104 42320,
  .add 42305 42105 42320,.add 42306 42106 42320]

def firstAssignments (k : ℕ) : List Assignment := [
  .literal 42321 1,.literal 42322 2,.literal 42323 (134*k+24),
  .add 42310 3114 42320,.add 42311 3115 42320,.add 42312 3116 42320,
  .add 42313 42306 42320,.add 42314 42305 42320,.add 42316 3120 42320,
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
  (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k).length,(program (firstAssignments k)).length,
  (NLAFFTClientPolynomialMultipointProgram.rootProgram k).length,(program denominatorAssignments).length,
  (NLAFFTClientPolynomialMultipointProgram.rootProgram k).length,(program quotientAssignments).length,
  NLAComplexQuotientArrayProgram.arrayProgram.length,(program returnAssignments).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ→Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k)
  | 2 => call k 2 3 (program (firstAssignments k))
  | 3 => call k 3 4 (NLAFFTClientPolynomialMultipointProgram.rootProgram k)
  | 4 => call k 4 5 (program denominatorAssignments)
  | 5 => call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k)
  | 6 => call k 6 7 (program quotientAssignments)
  | 7 => call k 7 8 NLAComplexQuotientArrayProgram.arrayProgram
  | 8 => call k 8 9 (program returnAssignments)
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 10).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 10).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block k)

def kernelBlockLengths (k : ℕ) (numerator multipoint : Program) : List ℕ := [(program cacheAssignments).length,
  numerator.length,(program (firstAssignments k)).length,
  multipoint.length,(program denominatorAssignments).length,
  multipoint.length,(program quotientAssignments).length,
  NLAComplexQuotientArrayProgram.arrayProgram.length,(program returnAssignments).length,1]

def kernelAddress (k : ℕ) (numerator multipoint : Program) (b : ℕ) : ℕ := ((kernelBlockLengths k numerator multipoint).take b).sum

def kernelCall (k : ℕ) (numerator multipoint : Program) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress k numerator multipoint b) (.copy 0 0 (kernelAddress k numerator multipoint next)))

def kernelBlock (k : ℕ) (numerator multipoint : Program) : ℕ→Program
  | 0 => kernelCall k numerator multipoint 0 1 (program cacheAssignments)
  | 1 => kernelCall k numerator multipoint 1 2 numerator
  | 2 => kernelCall k numerator multipoint 2 3 (program (firstAssignments k))
  | 3 => kernelCall k numerator multipoint 3 4 multipoint
  | 4 => kernelCall k numerator multipoint 4 5 (program denominatorAssignments)
  | 5 => kernelCall k numerator multipoint 5 6 multipoint
  | 6 => kernelCall k numerator multipoint 6 7 (program quotientAssignments)
  | 7 => kernelCall k numerator multipoint 7 8 NLAComplexQuotientArrayProgram.arrayProgram
  | 8 => kernelCall k numerator multipoint 8 9 (program returnAssignments)
  | _ => [.halt]

def kernelRootProgram (k : ℕ) (numerator multipoint : Program) : Program := (List.range 10).flatMap (kernelBlock k numerator multipoint)

def kernelBeforeBlocks (k : ℕ) (numerator multipoint : Program) (b : ℕ) : Program := ((List.range 10).take b).flatMap (kernelBlock k numerator multipoint)

def kernelAfterBlocks (k : ℕ) (numerator multipoint : Program) (b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (kernelBlock k numerator multipoint)

theorem kernel_block_length (k : ℕ) (numerator multipoint : Program) (b : ℕ) (hb : b<10) :
    (kernelBlock k numerator multipoint b).length=(kernelBlockLengths k numerator multipoint).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_root_split (k : ℕ) (numerator multipoint : Program) (b : ℕ) (hb : b<10) :
    kernelRootProgram k numerator multipoint=kernelBeforeBlocks k numerator multipoint b++
      kernelBlock k numerator multipoint b++kernelAfterBlocks k numerator multipoint b := by
  interval_cases b <;> simp [kernelRootProgram,kernelBeforeBlocks,kernelAfterBlocks,List.range_succ,List.append_assoc]

theorem kernel_beforeBlocks_length (k : ℕ) (numerator multipoint : Program) (b : ℕ) (hb : b<10) :
    (kernelBeforeBlocks k numerator multipoint b).length=kernelAddress k numerator multipoint b := by
  interval_cases b <;> simp [kernelBeforeBlocks,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]

theorem block_length (k b : ℕ) (hb : b<10) : (block k b).length=(blockLengths k).getD b 0 :=
  kernel_block_length k (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k)
    (NLAFFTClientPolynomialMultipointProgram.rootProgram k) b hb

theorem root_split (k b : ℕ) (hb : b<10) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b :=
  kernel_root_split k (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k)
    (NLAFFTClientPolynomialMultipointProgram.rootProgram k) b hb

theorem beforeBlocks_length (k b : ℕ) (hb : b<10) : (beforeBlocks k b).length=address k b :=
  kernel_beforeBlocks_length k (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k)
    (NLAFFTClientPolynomialMultipointProgram.rootProgram k) b hb

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 10)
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

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 9) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 9 (by decide),←beforeBlocks_length k 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 9) (afterBlocks k 9) .halt

end NLAFFTClientScalarCauchyQueryProgram
