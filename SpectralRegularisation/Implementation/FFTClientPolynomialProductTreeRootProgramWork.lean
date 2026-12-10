module

/- Attributed source port of PolynomialProductTreeRootProgramWork; original pinned source SHA256 fc312c72151afaf1069d6ff5e19ac70ccbf5cb505d9b93f7f52c696247ac3ccf. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelProgramWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLayoutWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 2200 0 7,.add 2210 15 7,.add 2211 17 7,.add 1004 0 7]

def leafAssignments (k : ℕ) : List Assignment := [
  .literal 7 0,.add 2201 64 7,.add 2202 65 7,.literal 2212 (67*k+4),.literal 2216 2,.literal 2215 1,
  .mul 2207 2212 2216,.add 2048 2200 7,.add 2049 2201 7,.add 2050 2210 7,
  .add 2051 2211 7,.add 2055 2207 7]

def loopAssignments : List Assignment := [
  .literal 7 0,.literal 2203 0,.add 2204 2201 7,.literal 2205 2,.add 2206 2211 7,
  .mul 2217 2204 2207,.add 2208 2206 2217]

def halfAssignments : List Assignment := [.literal 7 0,.add 64 2204 7]

def parentAssignments : List Assignment := [
  .literal 7 0,.add 2080 66 7,.add 2081 2205 7,.add 2082 2206 7,.add 2083 2208 7,
  .add 2084 2207 7,.add 2213 2205 2205,.sub 2213 2213 2215,.mul 2214 2212 2213,.add 2085 2214 7]

def advanceAssignments : List Assignment := [
  .literal 7 0,.add 2204 2086 7,.add 2205 2213 7,.add 2206 2208 7,.add 2207 2214 7,
  .mul 2217 2204 2207,.add 2208 2206 2217]

def blockLengths (k : ℕ) : List ℕ := [6,8,13,42,8,1,3,8,11,
  (NLAFFTClientPolynomialProductTreeLevel.levelProgram k).length,8,1,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAToomRadixCapacity.capacityProgram 2)
  | 2 => call k 2 3 (program (leafAssignments k))
  | 3 => call k 3 4 NLAPolynomialProductTreeLeafArray.leafArrayProgram
  | 4 => call k 4 5 (program loopAssignments)
  | 5 => [.indexBranchLT 2203 2202 (address k 6) (address k 12)]
  | 6 => call k 6 7 (program halfAssignments)
  | 7 => call k 7 8 (NLAFixedNaturalQuotient.quotientProgram 2)
  | 8 => call k 8 9 (program parentAssignments)
  | 9 => call k 9 10 (NLAFFTClientPolynomialProductTreeLevel.levelProgram k)
  | 10 => call k 10 11 (program advanceAssignments)
  | 11 => [.indexAdd 2203 2203 2215 (address k 5)]
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 13).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 13).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 13).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 13) : (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,leafAssignments,
    loopAssignments,halfAssignments,parentAssignments,advanceAssignments,
    NLAToomRadixCapacity.capacityProgram_length,NLAPolynomialProductTreeLeafArray.leafArrayProgram_length,
    NLAFixedNaturalQuotient.quotientProgram_length]

theorem root_split (k b : ℕ) (hb : b < 13) :
    rootProgram k = beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 13) : (beforeBlocks k b).length = address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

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
    (rootProgram k).length = (NLAQuotientProductClientBackend.rootProgram k).length+132 := by
  rw [root_split k 12 (by decide),List.length_append,List.length_append,
    beforeBlocks_length k 12 (by decide),afterBlocks_last]
  simp [block,address,blockLengths,NLAFFTClientPolynomialProductTreeLevel.levelProgram_length]
  omega

theorem guard_fetch (k : ℕ) :
    (rootProgram k)[address k 5]? = some (.indexBranchLT 2203 2202 (address k 6) (address k 12)) := by
  rw [root_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5)
      (.indexBranchLT 2203 2202 (address k 6) (address k 12))

theorem increment_fetch (k : ℕ) :
    (rootProgram k)[address k 11]? = some (.indexAdd 2203 2203 2215 (address k 5)) := by
  rw [root_split k 11 (by decide),←beforeBlocks_length k 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 11) (afterBlocks k 11) (.indexAdd 2203 2203 2215 (address k 5))

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 12) : Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]? = some .halt
  rw [hpc,root_split k 12 (by decide),←beforeBlocks_length k 12 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 12) (afterBlocks k 12) .halt

end NLAFFTClientPolynomialProductTreeRootProgram
