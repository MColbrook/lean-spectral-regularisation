module

/- Attributed source port of PolynomialRemainderPairProgramWork; original pinned source SHA256 e0ceda1ba0d9dfbd94d89f14b216c5fb7567378fd1c0fc9145fcc2262aa39a41. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderNodeBoundsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderPairProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def firstAssignments : List Assignment := [
  .literal 7 0,.literal 2410 2,.mul 2412 2400 2410,.add 2300 2412 7,.literal 2411 1,
  .add 2301 2400 2411,.add 2302 2401 7,.add 2303 2402 7,.add 2304 2404 7,
  .add 2305 2400 7,.add 2306 2403 7]

def secondAssignments : List Assignment := [
  .literal 7 0,.add 2300 2412 7,.add 2301 2400 2411,.add 2302 2401 7,
  .add 2303 2402 2405,.add 2304 2404 7,.add 2305 2400 7,.add 2306 2403 2412]

def blockLengths (k : ℕ) : List ℕ := [12,(NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length,
  9,(NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program firstAssignments)
  | 1 => call k 1 2 (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k)
  | 2 => call k 2 3 (program secondAssignments)
  | 3 => call k 3 4 (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k)
  | _ => [.halt]

def pairProgram (k : ℕ) : Program := (List.range 5).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 5).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 5).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 5) : (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,firstAssignments,secondAssignments]

theorem pair_split (k b : ℕ) (hb : b < 5) :
    pairProgram k = beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [pairProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 5) : (beforeBlocks k b).length = address k b := by
  have hlengths : (List.range 5).map (fun j => (block k j).length) = blockLengths k := by
    change [(block k 0).length,(block k 1).length,(block k 2).length,
      (block k 3).length,(block k 4).length] = blockLengths k
    rw [block_length k 0 (by decide),block_length k 1 (by decide),
      block_length k 2 (by decide),block_length k 3 (by decide),
      block_length k 4 (by decide)]
    rfl
  change (((List.range 5).take b).flatMap (block k)).length = ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,hlengths]

theorem pair_at_call (k b next : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block k b = call k b next kernel) :
    pairProgram k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [pair_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block k b = call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc = address k b) (steps : ℕ)
    (he : execute kernel steps {initial with pc := 0} = some result) (hh : Halted kernel result) :
    execute (pairProgram k) (steps+1) initial = some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source = initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0} = initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  rw [←pair_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←pair_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (pairProgram k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

theorem pairProgram_length (k : ℕ) :
    (pairProgram k).length = 2*(NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length+22 := by
  simp [pairProgram,List.range_succ,block_length,blockLengths]
  omega

theorem pair_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 4) : Halted (pairProgram k) s := by
  change (pairProgram k)[s.pc]? = some .halt
  rw [hpc,pair_split k 4 (by decide),←beforeBlocks_length k 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 4) (afterBlocks k 4) .halt

end NLAFFTClientPolynomialRemainderPairProgram
