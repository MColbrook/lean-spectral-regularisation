module

/- Attributed source port of PolynomialArrayEvaluationProgramWork; original pinned source SHA256 53c1009d042bd49d82d33051f5d291de819982ca2ff3b9a237e4be8afd0a35f2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientIntegerNodeMultipointWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed outer controller for evaluating an ordinary array of polynomial
coefficient rows at generated rational nodes. This file defines actual
setup, guard, scalar-call, copy and advance blocks. Complete loop execution
and its polynomial-matrix application are separate following proofs. -/
noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs0=entry count,1=coefficient count,2=sample count,15=coefficient
base,16=sample-result base,17=arena,18=node base. -/
def setupAssignments : List Assignment := [
  .literal 7009 0,.add 7000 0 7009,.add 7001 1 7009,.add 7002 2 7009,
  .add 7003 15 7009,.add 7004 16 7009,.add 7005 18 7009,.add 7006 17 7009,
  .literal 7007 0,.literal 7010 1,.add 7011 7001 7001,.add 7012 7002 7002]

def evaluationAssignments : List Assignment := [
  .add 0 7001 7009,.add 1 7002 7009,.add 15 7003 7009,
  .add 16 7005 7009,.add 17 7006 7009]

def copyAssignments : List Assignment := [
  .add 0 7012 7009,.add 15 2636 7009,.add 16 7004 7009]

def advanceAssignments : List Assignment := [
  .add 7003 7003 7011,.add 7004 7004 7012]

def blockLengths (k : ℕ) : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,1,
  (NLANaturalIndexCode.program evaluationAssignments).length,
  (NLAFFTClientIntegerNodeMultipoint.program k).length,
  (NLANaturalIndexCode.program copyAssignments).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program advanceAssignments).length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => [.indexBranchLT 7007 7000 (address k 2) (address k 7)]
  | 2 => call k 2 3 (NLANaturalIndexCode.program evaluationAssignments)
  | 3 => call k 3 4 (NLAFFTClientIntegerNodeMultipoint.program k)
  | 4 => call k 4 5 (NLANaturalIndexCode.program copyAssignments)
  | 5 => call k 5 6 copyWordsProgram
  | 6 => (NLANaturalIndexCode.program advanceAssignments).map
      (relocateInstruction (address k 6) (.indexAdd 7007 7007 7010 (address k 1)))
  | _ => [.halt]

def arrayProgram (k : ℕ) : Program := (List.range 8).flatMap (block k)
def beforeBlocks (k b : ℕ) : Program := ((List.range 8).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (block k)

def jump (s : MachineState) (pc : ℕ) : MachineState := {s with pc:=pc}

def callResult (k b next : ℕ) (s : MachineState) : MachineState :=
  jump (relocateState (address k b) s) (address k next)

theorem block_length (k b : ℕ) (hb : b<8) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (k b : ℕ) (hb : b<8) :
    arrayProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;>
    simp [arrayProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem block_lengths (k : ℕ) :
    (List.range 8).map (fun j => (block k j).length) = blockLengths k := by
  change [(block k 0).length,(block k 1).length,(block k 2).length,(block k 3).length,(block k 4).length,(block k 5).length,(block k 6).length,(block k 7).length] = blockLengths k
  rw [block_length k 0 (by decide),block_length k 1 (by decide),block_length k 2 (by decide),block_length k 3 (by decide),block_length k 4 (by decide),block_length k 5 (by decide),block_length k 6 (by decide),block_length k 7 (by decide)]
  rfl

theorem beforeBlocks_length (k b : ℕ) (hb : b<8) :
    (beforeBlocks k b).length=address k b := by
  change (((List.range 8).take b).flatMap (block k)).length =
    ((blockLengths k).take b).sum
  rw [List.length_flatMap,List.map_take,block_lengths k]

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block k b=call k b next kernel) :
    arrayProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<8)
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
      some (.indexBranchLT 7007 7000 (address k 2) (address k 7)) := by
  rw [program_split k 1 (by decide),←beforeBlocks_length k 1 (by decide)]
  simp [block]

theorem program_halted (k : ℕ) (s : MachineState) (hpc : s.pc=address k 7) :
    Halted (arrayProgram k) s := by
  rw [Halted,hpc,program_split k 7 (by decide),←beforeBlocks_length k 7 (by decide)]
  simp [block]

/-- The final pointer update stops before an actual charged loop-counter
increment, so the generic counted-loop trace can be applied directly. -/
theorem program_at_advance (k : ℕ) :
    arrayProgram k=embedProgram (beforeBlocks k 6)
      (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 6)
      (.indexAdd 7007 7007 7010 (address k 1)) := by
  rw [program_split k 6 (by decide)]
  simp only [embedProgram,block,beforeBlocks_length k 6 (by decide)]

theorem advance_bump_instruction (k : ℕ) :
    (arrayProgram k)[address k 6+advanceAssignments.length]?=
      some (.indexAdd 7007 7007 7010 (address k 1)) := by
  have h := embedProgram_instruction (beforeBlocks k 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 6)
    (.indexAdd 7007 7007 7010 (address k 1)) .halt advanceAssignments.length (by rfl)
  rw [←program_at_advance,beforeBlocks_length k 6 (by decide)] at h
  exact h

end NLAFFTClientPolynomialArrayEvaluationProgram
