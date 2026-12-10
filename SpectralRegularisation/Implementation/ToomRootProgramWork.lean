module

/- One fixed arbitrary-count Toom root wrapper. Construction and call interfaces
    here do not alone establish the eventual ProductBackend contract. -/
public import SpectralRegularisation.Implementation.ToomRadixCapacityWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
namespace NLAToomRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController

def cacheAssignments : List Assignment := [
  .literal 7 0,.add 1004 0 7,.add 1005 15 7,.add 1006 16 7,
  .add 1007 17 7,.add 1008 18 7]

def leftPadAssignments : List Assignment := [
  .literal 7 0,.add 0 64 7,.add 1 1004 7,.add 16 1005 7,.add 17 1008 7]

def rightPadAssignments : List Assignment := [
  .literal 7 0,.add 0 64 7,.add 1 1004 7,.add 16 1006 7,
  .literal 60 2,.mul 61 64 60,.add 17 1008 61]

def controllerAssignments : List Assignment := [
  .literal 7 0,.add 1001 1008 7,.literal 60 64,.mul 61 64 60,
  .add 1000 1008 61,.literal 1002 0]

def cropAssignments : List Assignment := [
  .literal 7 0,.literal 60 2,.mul 0 1004 60,.literal 61 1,.sub 0 0 61,
  .mul 0 0 60,.literal 60 4,.mul 61 64 60,.add 15 1008 61,.add 16 1007 7]

def blockLengths (k : ℕ) : List ℕ := [7,8,6,41,8,41,7,(controller k).length,11,12,1]
def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program cacheAssignments)
  | 1 => call k 1 2 (NLAToomRadixCapacity.capacityProgram k)
  | 2 => call k 2 3 (program leftPadAssignments)
  | 3 => call k 3 4 NLAPolynomialPadCopy.padCopyProgram
  | 4 => call k 4 5 (program rightPadAssignments)
  | 5 => call k 5 6 NLAPolynomialPadCopy.padCopyProgram
  | 6 => call k 6 7 (program controllerAssignments)
  | 7 => call k 7 8 (controller k)
  | 8 => call k 8 9 (program cropAssignments)
  | 9 => call k 9 10 copyWordsProgram
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 11).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 11).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 11) :
    (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,leftPadAssignments,
    rightPadAssignments,controllerAssignments,cropAssignments,NLAToomRadixCapacity.capacityProgram_length,
    NLAPolynomialPadCopy.padCopyProgram_length,copyWordsProgram_length]

theorem root_split (k b : ℕ) (hb : b < 11) :
    rootProgram k = beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rootProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 11) : (beforeBlocks k b).length = address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 11)
    (hBlock : block k b = call k b next kernel) :
    rootProgram k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  jumpState (relocateState (address k b) result) (address k next)

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 11)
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
    copy_self_execute (rootProgram k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

theorem afterBlocks_last (k : ℕ) : afterBlocks k 10 = [] := by
  have hDrop : (List.range 11).drop (List.range 11).length = [] := List.drop_length
  have hDrop' : (List.range 11).drop 11 = [] := by simpa only [List.length_range] using hDrop
  change ((List.range 11).drop 11).flatMap (block k) = []
  rw [hDrop']
  rfl

theorem rootProgram_length (k : ℕ) : (rootProgram k).length = (controller k).length+142 := by
  rw [root_split k 10 (by decide),List.length_append,List.length_append,
    beforeBlocks_length k 10 (by decide),afterBlocks_last]
  simp [block,address,blockLengths]
  omega

theorem last_address (k : ℕ) : address k 10+1 = (rootProgram k).length := by
  rw [rootProgram_length]
  simp [address,blockLengths]
  omega

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 10) :
    Halted (rootProgram k) s := by
  change (rootProgram k)[s.pc]? = some .halt
  rw [hpc,root_split k 10 (by decide),←beforeBlocks_length k 10 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 10) (afterBlocks k 10) .halt

end NLAToomRootProgram
