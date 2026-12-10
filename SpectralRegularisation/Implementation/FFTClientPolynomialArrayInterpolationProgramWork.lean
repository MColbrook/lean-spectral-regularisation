module

/- Attributed source port of PolynomialArrayInterpolationProgramWork; original pinned source SHA256 ec29fe796aabead552cdab48631d0affeb3207df4fb5b27341c955d27c09079e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientIntegerNodeInterpolationPointerWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed row interpolation controller for point-major value tables.
Inputs0=entrycount,1=pointcount,15=valuesbase,16=coefficientoutput.
The program computes temporary values/nodes/arena addresses, gathers each
ordinary value vector, executes generated-node interpolation and copies its
ordinary coefficients. Whole execution follows in separate proof files. -/
noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 9710 0,.add 9700 0 9710,.add 9701 1 9710,
  .add 9702 15 9710,.add 9703 16 9710,.literal 9711 1,.literal 9712 2,
  .mul 9713 9712 9701,.mul 9714 9713 9700,.mul 9715 9712 9700,
  .add 9716 9703 9714,.add 9704 9716 9715,
  .add 9705 9704 9713,.add 9706 9705 9713,
  .literal 9707 0,.add 9708 9702 9710,.add 9709 9703 9710]

def gatherAssignments : List Assignment := [
  .add 0 9701 9710,.add 16 9708 9710,.add 17 9704 9710,.add 20 9700 9710]

def interpolationAssignments : List Assignment := [
  .add 0 9701 9710,.add 15 9704 9710,.add 16 9705 9710,.add 17 9706 9710]

def copyAssignments : List Assignment := [
  .add 0 9713 9710,.add 15 3116 9710,.add 16 9709 9710]

def advanceAssignments : List Assignment := [
  .add 9708 9708 9712,.add 9709 9709 9713]

def blockLengths (k : ℕ) : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,1,
  (NLANaturalIndexCode.program gatherAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (NLANaturalIndexCode.program interpolationAssignments).length,(NLAFFTClientIntegerNodeInterpolation.program k).length,
  (NLANaturalIndexCode.program copyAssignments).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program advanceAssignments).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => [.indexBranchLT 9707 9700 (address k 2) (address k 9)]
  | 2 => call k 2 3 (NLANaturalIndexCode.program gatherAssignments)
  | 3 => call k 3 4 NLAToomStridedGather.gatherProgram
  | 4 => call k 4 5 (NLANaturalIndexCode.program interpolationAssignments)
  | 5 => call k 5 6 (NLAFFTClientIntegerNodeInterpolation.program k)
  | 6 => call k 6 7 (NLANaturalIndexCode.program copyAssignments)
  | 7 => call k 7 8 copyWordsProgram
  | 8 => (NLANaturalIndexCode.program advanceAssignments).map
      (relocateInstruction (address k 8) (.indexAdd 9707 9707 9711 (address k 1)))
  | _ => [.halt]

def arrayProgram (k : ℕ) : Program := (List.range 10).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 10).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block k)

def jump (s : MachineState) (pc : ℕ) : MachineState := {s with pc:=pc}

def callResult (k b next : ℕ) (s : MachineState) : MachineState :=
  jump (relocateState (address k b) s) (address k next)

theorem block_length (k b : ℕ) (hb : b<10) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (k b : ℕ) (hb : b<10) :
    arrayProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;>
    simp [arrayProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (k : ℕ) :
    (List.range 10).map (fun j => (block k j).length) = blockLengths k := by
  change [(block k 0).length,(block k 1).length,(block k 2).length,(block k 3).length,(block k 4).length,(block k 5).length,(block k 6).length,(block k 7).length,(block k 8).length,(block k 9).length] = blockLengths k
  rw [block_length k 0 (by decide),block_length k 1 (by decide),block_length k 2 (by decide),block_length k 3 (by decide),block_length k 4 (by decide),block_length k 5 (by decide),block_length k 6 (by decide),block_length k 7 (by decide),block_length k 8 (by decide),block_length k 9 (by decide)]
  rfl

theorem beforeBlocks_length (k b : ℕ) (hb : b<10) :
    (beforeBlocks k b).length=address k b := by
  change (((List.range 10).take b).flatMap (block k)).length =
    ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths k]

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block k b=call k b next kernel) :
    arrayProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block k b=call k b next kernel) (s result : MachineState)
    (hpc : s.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (arrayProgram k) (ticks+1) s=some (callResult k b next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks k b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length k b hb,Nat.add_zero]
  have hEmbed := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks source result he
  rw [hStart,←program_at_call k b next kernel hb hBlock] at hEmbed
  have hAt := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←program_at_call k b next kernel hb hBlock,beforeBlocks_length k b hb] at hAt
  change (arrayProgram k)[address k b+result.pc]?=
    some (.copy 0 0 (address k next)) at hAt
  have hStep : execute (arrayProgram k) 1 (relocateState (address k b) result)=
      some (callResult k b next result) := by
    simp [execute,step,hAt,callResult,jump,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length k b hb] using hStep

theorem guard_instruction (k : ℕ) :
    (arrayProgram k)[address k 1]?=
      some (.indexBranchLT 9707 9700 (address k 2) (address k 9)) := by
  rw [program_split k 1 (by decide),←beforeBlocks_length k 1 (by decide)]
  simp [block]

theorem program_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 9) :
    Halted (arrayProgram k) s := by
  rw [Halted,hpc,program_split k 9 (by decide),←beforeBlocks_length k 9 (by decide)]
  simp [block]

/-- The final pointer update stops before an actual charged loop-counter
increment, so the generic counted-loop trace can be applied directly. -/
theorem program_at_advance (k : ℕ) :
    arrayProgram k=embedProgram (beforeBlocks k 8)
      (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 8)
      (.indexAdd 9707 9707 9711 (address k 1)) := by
  rw [program_split k 8 (by decide)]
  simp only [embedProgram,block,beforeBlocks_length k 8 (by decide)]

theorem advance_bump_instruction (k : ℕ) :
    (arrayProgram k)[address k 8+advanceAssignments.length]?=
      some (.indexAdd 9707 9707 9711 (address k 1)) := by
  have h := embedProgram_instruction (beforeBlocks k 8)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 8)
    (.indexAdd 9707 9707 9711 (address k 1)) .halt advanceAssignments.length (by rfl)
  rw [←program_at_advance,beforeBlocks_length k 8 (by decide)] at h
  exact h

end NLAFFTClientPolynomialArrayInterpolationProgram
