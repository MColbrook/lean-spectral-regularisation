module

/- Attributed source port of PolynomialWeightedTreeProgramWork; original pinned source SHA256 976205219d412160e58879ad22cb3437bb25aa7037a8e434abe551706b338c18. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationLeafRefinementWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLevelRefinementWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialWeightedTreeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 3100 0 7,.add 3101 15 7,.add 3102 16 7,.add 3103 17 7]

def leafAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 3104 2201 7,.add 3105 2202 7,.literal 3106 (67*k+4),
  .literal 3107 (2*(67*k+4)),.literal 3108 1,.literal 3109 2,
  .mul 3110 3106 2205,.add 3111 2206 3110,
  .add 2048 3100 7,.add 2049 3104 7,.add 2050 3102 7,.add 2051 3111 7,.mul 2055 3107 3109]

def loopAssignments : List Assignment := [
  .literal 7 0,.literal 3112 0,.add 3113 3104 7,.literal 3114 2,
  .add 3115 3103 7,.add 3116 3111 7,.mul 3117 3106 3114,.mul 3118 3107 3114,
  .mul 3119 3113 3118,.add 3120 3116 3119]

def halfAssignments : List Assignment := [.literal 7 0,.add 64 3113 7]

def parentAssignments : List Assignment := [
  .literal 7 0,.add 3000 66 7,.add 3001 3114 7,.add 3002 3116 7,.add 3003 3115 7,
  .add 3004 3120 7,.add 3005 3118 7,.add 3006 3117 7,
  .add 3121 3114 3114,.sub 3121 3121 3108,.mul 3122 3107 3121,.add 3007 3122 7,
  .mul 3123 3106 3121,.mul 3124 3113 3117,.add 3124 3115 3124]

def advanceAssignments : List Assignment := [
  .literal 7 0,.add 3113 3008 7,.add 3114 3121 7,.add 3115 3124 7,.add 3116 3120 7,
  .add 3117 3123 7,.add 3118 3122 7,.mul 3119 3113 3118,.add 3120 3116 3119]

def blockLengths (k : ℕ) : List ℕ := [6,(NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k).length,
  15,42,11,1,3,8,16,(NLAFFTClientPolynomialInterpolationLevelProgram.levelProgram k).length,10,1,1]
def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))
def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAFFTClientPolynomialProductTreeRootProgram.rootProgram k)
  | 2 => call k 2 3 (program (leafAssignments k))
  | 3 => call k 3 4 NLAPolynomialInterpolationLeafArray.leafArrayProgram
  | 4 => call k 4 5 (program loopAssignments)
  | 5 => [.indexBranchLT 3112 3105 (address k 6) (address k 12)]
  | 6 => call k 6 7 (program halfAssignments)
  | 7 => call k 7 8 (NLAFixedNaturalQuotient.quotientProgram 2)
  | 8 => call k 8 9 (program parentAssignments)
  | 9 => call k 9 10 (NLAFFTClientPolynomialInterpolationLevelProgram.levelProgram k)
  | 10 => call k 10 11 (program advanceAssignments)
  | 11 => [.indexAdd 3112 3112 3108 (address k 5)]
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 13).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 13).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 13).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 13) : (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,leafAssignments,
    loopAssignments,halfAssignments,parentAssignments,advanceAssignments,
    NLAPolynomialInterpolationLeafArray.leafArrayProgram_length,NLAFixedNaturalQuotient.quotientProgram_length]

theorem root_split (k b : ℕ) (hb : b < 13) :
    rootProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (k : ℕ) :
    (List.range 13).map (fun j => (block k j).length) = blockLengths k := by
  change [(block k 0).length,(block k 1).length,(block k 2).length,(block k 3).length,(block k 4).length,(block k 5).length,(block k 6).length,(block k 7).length,(block k 8).length,(block k 9).length,(block k 10).length,(block k 11).length,(block k 12).length] = blockLengths k
  rw [block_length k 0 (by decide),block_length k 1 (by decide),block_length k 2 (by decide),block_length k 3 (by decide),block_length k 4 (by decide),block_length k 5 (by decide),block_length k 6 (by decide),block_length k 7 (by decide),block_length k 8 (by decide),block_length k 9 (by decide),block_length k 10 (by decide),block_length k 11 (by decide),block_length k 12 (by decide)]
  rfl

theorem beforeBlocks_length (k b : ℕ) (hb : b < 13) : (beforeBlocks k b).length=address k b := by
  change (((List.range 13).take b).flatMap (block k)).length =
    ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths k]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block k b=call k b next kernel) :
    rootProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 13)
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

theorem guard_fetch (k : ℕ) : (rootProgram k)[address k 5]?=
    some (.indexBranchLT 3112 3105 (address k 6) (address k 12)) := by
  rw [root_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5)
      (.indexBranchLT 3112 3105 (address k 6) (address k 12))

theorem increment_fetch (k : ℕ) : (rootProgram k)[address k 11]?=
    some (.indexAdd 3112 3112 3108 (address k 5)) := by
  rw [root_split k 11 (by decide),←beforeBlocks_length k 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 11) (afterBlocks k 11) (.indexAdd 3112 3112 3108 (address k 5))

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 12) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]?=some .halt
  rw [hpc,root_split k 12 (by decide),←beforeBlocks_length k 12 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 12) (afterBlocks k 12) .halt

end NLAFFTClientPolynomialWeightedTreeProgram
