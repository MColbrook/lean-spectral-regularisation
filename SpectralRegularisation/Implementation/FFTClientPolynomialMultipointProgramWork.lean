module

/- Attributed source port of PolynomialMultipointProgramWork; original pinned source SHA256 d53f48f0d03cc64853a99c8f29a5156f70a9d9e394925074f9d422b30b0950a0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointLayoutWork

@[expose] public section


noncomputable section
namespace NLAFFTClientPolynomialMultipointProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 2600 0 7,.add 2601 1 7,.add 2602 15 7,.add 2603 16 7,.add 2604 17 7,
  .add 0 2601 7,.add 15 2603 7]

def allocationAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 2605 2201 7,.add 2606 2202 7,.add 2607 2206 7,.literal 2608 (67*k+4),
  .mul 2610 2205 2608,.add 2609 2607 2610,.literal 2611 1,.add 2612 2606 2611,
  .literal 2613 2,.mul 2614 2613 2605,.mul 2615 2612 2614,.add 2616 2609 2615,
  .add 2617 2600 2605,.add 2617 2617 2613,.literal 2619 (134*k+24),
  .mul 2620 2619 2617,.add 2620 2616 2620,
  .add 2300 2600 7,.add 2301 2205 7,.add 2302 2602 7,.add 2303 2607 7,
  .add 2304 2616 7,.add 2305 2605 7,.add 2306 2609 7]

def loopAssignments : List Assignment := [
  .literal 7 0,.literal 2630 0,.add 2631 2606 7,.literal 2632 1,.add 2633 2605 7,.literal 2634 1,
  .add 2635 2607 7,.add 2636 2609 7,.add 2637 2609 2614,.literal 2638 2]

def halfAssignments : List Assignment := [.literal 7 0,.add 64 2633 7]

def levelAssignments : List Assignment := [
  .literal 7 0,.add 2640 66 7,.mul 2641 2634 2638,.add 2642 2640 2632,
  .mul 2643 2608 2642,.mul 2644 2641 2643,.sub 2645 2635 2644,
  .add 2480 2634 7,.add 2481 2640 7,.add 2482 2636 7,.add 2483 2645 7,
  .add 2484 2637 7,.add 2485 2616 7,.add 2486 2643 7]

def advanceAssignments : List Assignment := [
  .literal 7 0,.add 2633 2640 7,.add 2634 2641 7,.add 2635 2645 7,
  .add 2636 2637 7,.add 2637 2637 2614]

def blockLengths (k : ℕ) : List ℕ := [9,
  (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k).length,26,
  (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length,11,1,3,8,15,
  (NLAFFTClientPolynomialRemainderLevelProgram.levelProgram k).length,7,1,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k)
  | 2 => call k 2 3 (program (allocationAssignments k))
  | 3 => call k 3 4 (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k)
  | 4 => call k 4 5 (program loopAssignments)
  | 5 => [.indexBranchLT 2630 2631 (address k 6) (address k 12)]
  | 6 => call k 6 7 (program halfAssignments)
  | 7 => call k 7 8 (NLAFixedNaturalQuotient.quotientProgram 2)
  | 8 => call k 8 9 (program levelAssignments)
  | 9 => call k 9 10 (NLAFFTClientPolynomialRemainderLevelProgram.levelProgram k)
  | 10 => call k 10 11 (program advanceAssignments)
  | 11 => [.indexAdd 2630 2630 2632 (address k 5)]
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 13).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 13).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 13).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 13) : (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,allocationAssignments,
    loopAssignments,halfAssignments,levelAssignments,advanceAssignments,
    NLAFixedNaturalQuotient.quotientProgram_length]

theorem root_split (k b : ℕ) (hb : b < 13) :
    rootProgram k = beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (k : ℕ) :
    (List.range 13).map (fun j => (block k j).length) = blockLengths k := by
  change [(block k 0).length,(block k 1).length,(block k 2).length,(block k 3).length,(block k 4).length,(block k 5).length,(block k 6).length,(block k 7).length,(block k 8).length,(block k 9).length,(block k 10).length,(block k 11).length,(block k 12).length] = blockLengths k
  rw [block_length k 0 (by decide),block_length k 1 (by decide),block_length k 2 (by decide),block_length k 3 (by decide),block_length k 4 (by decide),block_length k 5 (by decide),block_length k 6 (by decide),block_length k 7 (by decide),block_length k 8 (by decide),block_length k 9 (by decide),block_length k 10 (by decide),block_length k 11 (by decide),block_length k 12 (by decide)]
  rfl

theorem beforeBlocks_length (k b : ℕ) (hb : b < 13) : (beforeBlocks k b).length = address k b := by
  change (((List.range 13).take b).flatMap (block k)).length =
    ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths k]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block k b = call k b next kernel) :
    rootProgram k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block k b = call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc = address k b) (steps : ℕ)
    (he : execute kernel steps {initial with pc := 0} = some result) (hh : Halted kernel result) :
    execute (rootProgram k) (steps+1) initial = some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source = initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0} = initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  rw [←root_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←root_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (rootProgram k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

theorem afterBlocks_last (k : ℕ) : afterBlocks k 12 = [] := by
  have hDrop : (List.range 13).drop (List.range 13).length = [] := List.drop_length
  have hDrop' : (List.range 13).drop 13 = [] := by simpa only [List.length_range] using hDrop
  change ((List.range 13).drop 13).flatMap (block k) = []
  rw [hDrop']
  rfl

theorem rootProgram_length (k : ℕ) :
    (rootProgram k).length = (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k).length+
      (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length+
      (NLAFFTClientPolynomialRemainderLevelProgram.levelProgram k).length+82 := by
  have hsum (a b c : ℕ) :
      ([9,a,26,b,11,1,3,8,15,c,7,1,1] : List ℕ).sum = a+b+c+82 := by
    simp only [List.sum_cons,List.sum_nil]
    omega
  exact (List.length_flatMap (l := List.range 13) (f := block k)).trans
    ((congrArg List.sum (block_lengths k)).trans
      (hsum (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k).length
        (NLAFFTClientPolynomialRemainderNodeProgram.nodeProgram k).length
        (NLAFFTClientPolynomialRemainderLevelProgram.levelProgram k).length))

theorem guard_fetch (k : ℕ) :
    (rootProgram k)[address k 5]? = some (.indexBranchLT 2630 2631 (address k 6) (address k 12)) := by
  rw [root_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5)
      (.indexBranchLT 2630 2631 (address k 6) (address k 12))

theorem increment_fetch (k : ℕ) :
    (rootProgram k)[address k 11]? = some (.indexAdd 2630 2630 2632 (address k 5)) := by
  rw [root_split k 11 (by decide),←beforeBlocks_length k 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 11) (afterBlocks k 11) (.indexAdd 2630 2630 2632 (address k 5))

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 12) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]? = some .halt
  rw [hpc,root_split k 12 (by decide),←beforeBlocks_length k 12 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 12) (afterBlocks k 12) .halt

end NLAFFTClientPolynomialMultipointProgram
