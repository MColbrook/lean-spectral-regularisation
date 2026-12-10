module

/- Attributed source port of PolynomialRemainderNodeProgramWork; original pinned source SHA256 5ac50d6a3bfa5b9354ffd40303b4cf6257f314f5c2d935897c377a56e1231659. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialDivisionMachineWork
public import SpectralRegularisation.Implementation.PolynomialRemainderTreeAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderNodeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def divisionCode (k : ℕ) : Program := NLAFastMonicDivisionMachine.divisionProgram (NLAQuotientProductClientBackend.rootProgram k)

def inputAssignments : List Assignment := [
  .literal 7 0,.add 1041 2300 7,.add 1045 2301 7,.add 1040 2302 7,.add 1044 2303 7,.add 1047 2304 7]

def copyAssignments : List Assignment := [
  .literal 7 0,.literal 2350 1,.add 2351 1043 2350,.literal 2352 2,.mul 2351 2351 2352,
  .add 2351 2304 2351,.add 0 2305 7,.add 16 2351 7,.add 17 2306 7]

def minProgram : Program := [
  .indexBranchLT 2300 2305 1 2,.indexAdd 1 2300 7 3,.indexAdd 1 2305 7 3,.halt]

def minResult (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update s.indices 1 (min (s.indices 2300) (s.indices 2305))}

def blockLengths (k : ℕ) : List ℕ := [7,(divisionCode k).length,10,4,41,1]
def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program inputAssignments)
  | 1 => call k 1 2 (divisionCode k)
  | 2 => call k 2 3 (program copyAssignments)
  | 3 => call k 3 4 minProgram
  | 4 => call k 4 5 NLAPolynomialPadCopy.padCopyProgram
  | _ => [.halt]

def nodeProgram (k : ℕ) : Program := (List.range 6).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 6).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block k)

theorem divisionCode_length (k : ℕ) : (divisionCode k).length = 644+4*(NLAQuotientProductClientBackend.rootProgram k).length :=
  NLAFastMonicDivisionMachine.divisionProgram_length _

theorem block_length (k b : ℕ) (hb : b < 6) : (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,inputAssignments,copyAssignments,minProgram,
    NLAPolynomialPadCopy.padCopyProgram_length]

theorem node_split (k b : ℕ) (hb : b < 6) :
    nodeProgram k = beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [nodeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem mapped_block_lengths (k : ℕ) :
    (List.range 6).map (fun b=>(block k b).length)=blockLengths k := by
 have h0 : (block k 0).length=7 := block_length k 0 (by decide)
 have h1 : (block k 1).length=(divisionCode k).length := block_length k 1 (by decide)
 have h2 : (block k 2).length=10 := block_length k 2 (by decide)
 have h3 : (block k 3).length=4 := block_length k 3 (by decide)
 have h4 : (block k 4).length=41 := block_length k 4 (by decide)
 have h5 : (block k 5).length=1 := block_length k 5 (by decide)
 simpa only [List.range_succ,List.range_zero,List.map_append,List.map_singleton,List.map_nil,List.map_cons,
  List.nil_append,List.singleton_append,List.cons_append,List.append_nil,
  h0,h1,h2,h3,h4,h5,blockLengths]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 6) : (beforeBlocks k b).length = address k b := by
 unfold beforeBlocks address
 rw [List.length_flatMap,List.map_take,mapped_block_lengths]

theorem node_at_call (k b next : ℕ) (kernel : Program) (hb : b < 6)
    (hBlock : block k b = call k b next kernel) :
    nodeProgram k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b) (.copy 0 0 (address k next)) := by
  rw [node_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 6)
    (hBlock : block k b = call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc = address k b) (steps : ℕ)
    (he : execute kernel steps {initial with pc := 0} = some result) (hh : Halted kernel result) :
    execute (nodeProgram k) (steps+1) initial = some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source = initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0} = initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  rw [←node_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←node_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (nodeProgram k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

theorem minProgram_length : minProgram.length = 4 := rfl

theorem min_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 7 = 0) :
    execute minProgram 2 s = some (minResult s) := by
  by_cases h : s.indices 2300 < s.indices 2305
  · simp [execute,step,minProgram,minResult,hpc,hZero,h,min_eq_left (Nat.le_of_lt h)]
  · simp [execute,step,minProgram,minResult,hpc,hZero,h,min_eq_right (by omega : s.indices 2305 ≤ s.indices 2300)]

theorem min_halted (s : MachineState) : Halted minProgram (minResult s) := rfl

theorem min_indices (s : MachineState) (r : ℕ) (hr : r ≠ 1) : (minResult s).indices r = s.indices r := by
  simp [minResult,Function.update_of_ne hr]

theorem layout_sum (n : ℕ) : ([7,644+4*n,10,4,41,1] : List ℕ).sum=707+4*n := by
 simp only [List.sum_cons,List.sum_nil]
 omega

theorem nodeProgram_length (k : ℕ) :
    (nodeProgram k).length=707+4*(NLAQuotientProductClientBackend.rootProgram k).length := by
 unfold nodeProgram
 rw [List.length_flatMap,mapped_block_lengths]
 change ([7,(divisionCode k).length,10,4,41,1] : List ℕ).sum=_
 rw [divisionCode_length]
 exact layout_sum _

theorem node_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 5) : Halted (nodeProgram k) s := by
  change (nodeProgram k)[s.pc]? = some .halt
  rw [hpc,node_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5) .halt

end NLAFFTClientPolynomialRemainderNodeProgram
