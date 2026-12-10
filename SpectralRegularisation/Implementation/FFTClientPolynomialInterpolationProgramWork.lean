module

/- Attributed source port of PolynomialInterpolationProgramWork; original pinned source SHA256 b47adb97cc6169c626559499b3279c86090e39fae56437702d35fea4b868fdbc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.PolynomialDerivativeProgramWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.PolynomialInterpolationWeightsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 4000 0 7,.add 4001 15 7,.add 4002 16 7,.add 4003 17 7]

def derivativeAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 4004 2201 7,.add 4005 2202 7,.add 4006 2205 7,.add 4007 2206 7,
  .literal 4008 (67*k+4),.mul 4009 4008 4006,.add 4010 4007 4009,
  .add 0 4006 7,.add 15 4007 7,.add 16 4010 7]

def multipointAssignments : List Assignment := [
  .literal 7 0,.literal 4011 2,.mul 4013 4011 4004,.add 4012 4010 4013,
  .add 0 4004 7,.add 1 4000 7,.add 15 4010 7,.add 16 4001 7,.add 17 4012 7]

def weightAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 4014 2636 7,.add 4015 4014 4013,.add 4016 4013 4011,
  .literal 4017 (134*k+24),.mul 4018 4017 4016,.add 4019 4015 4018,
  .add 0 4000 7,.add 15 4002 7,.add 16 4014 7,.add 17 4019 7]

def weightedAssignments : List Assignment := [
  .literal 7 0,.mul 4020 4011 4000,.add 4021 4019 4020,
  .add 0 4000 7,.add 15 4001 7,.add 16 4019 7,.add 17 4021 7]

def blockLengths (k : ℕ) : List ℕ := [(program cacheAssignments).length,
  (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k).length,(program (derivativeAssignments k)).length,
  NLAPolynomialDerivativeMachine.derivativeProgram.length,(program multipointAssignments).length,
  (NLAFFTClientPolynomialMultipointProgram.rootProgram k).length,(program (weightAssignments k)).length,
  NLAComplexQuotientArrayProgram.arrayProgram.length,(program weightedAssignments).length,
  (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ→Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k)
  | 2 => call k 2 3 (program (derivativeAssignments k))
  | 3 => call k 3 4 NLAPolynomialDerivativeMachine.derivativeProgram
  | 4 => call k 4 5 (program multipointAssignments)
  | 5 => call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k)
  | 6 => call k 6 7 (program (weightAssignments k))
  | 7 => call k 7 8 NLAComplexQuotientArrayProgram.arrayProgram
  | 8 => call k 8 9 (program weightedAssignments)
  | 9 => call k 9 10 (NLAFFTClientPolynomialWeightedTreeProgram.rootProgram k)
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 11).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 11).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b<11) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b < 11) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (k : ℕ) :
    (List.range 11).map (fun j => (block k j).length) = blockLengths k := by
  change [(block k 0).length,(block k 1).length,(block k 2).length,(block k 3).length,(block k 4).length,(block k 5).length,(block k 6).length,(block k 7).length,(block k 8).length,(block k 9).length,(block k 10).length] = blockLengths k
  rw [block_length k 0 (by decide),block_length k 1 (by decide),block_length k 2 (by decide),block_length k 3 (by decide),block_length k 4 (by decide),block_length k 5 (by decide),block_length k 6 (by decide),block_length k 7 (by decide),block_length k 8 (by decide),block_length k 9 (by decide),block_length k 10 (by decide)]
  rfl

theorem beforeBlocks_length (k b : ℕ) (hb : b < 11) : (beforeBlocks k b).length=address k b := by
  change (((List.range 11).take b).flatMap (block k)).length =
    ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths k]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 11)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 11)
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

end NLAFFTClientPolynomialInterpolationProgram
