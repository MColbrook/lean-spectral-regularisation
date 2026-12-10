module

/- Attributed source port of BatchedCoreHalfSwapProgramWork; original pinned source SHA256 73985726f2b3ef62bfa555a811aeb1b0d54ed33998d5ae504ec2fdd21385319e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCopyWork

@[expose] public section

/-! Actual coefficient half swap. Inputs0=polynomial count,1=half count,
15=source,16=disjoint output. Each ordinary complex array has 2*h coefficients;
the program copies its high half before its low half. -/
noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 12305 0,.add 12300 0 12305,.add 12301 1 12305,
  .add 12302 15 12305,.add 12303 16 12305,.literal 12304 0,
  .literal 12306 1,.add 12307 12301 12301,.add 12308 12307 12307]

def highAssignments : List Assignment := [
  .add 0 12307 12305,.add 15 12302 12307,.add 16 12303 12305]

def lowAssignments : List Assignment := [
  .add 0 12307 12305,.add 15 12302 12305,.add 16 12303 12307]

def advanceAssignments : List Assignment := [
  .add 12302 12302 12308,.add 12303 12303 12308]

def blockLengths : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,1,
  (NLANaturalIndexCode.program highAssignments).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program lowAssignments).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program advanceAssignments).length,1]

def address (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => [.indexBranchLT 12304 12300 (address 2) (address 7)]
  | 2 => call 2 3 (NLANaturalIndexCode.program highAssignments)
  | 3 => call 3 4 copyWordsProgram
  | 4 => call 4 5 (NLANaturalIndexCode.program lowAssignments)
  | 5 => call 5 6 copyWordsProgram
  | 6 => (NLANaturalIndexCode.program advanceAssignments).map
      (relocateInstruction (address 6) (.indexAdd 12304 12304 12306 (address 1)))
  | _ => [.halt]

def swapProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<8) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) :
    swapProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [swapProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,blockLengths,block,call,List.range_succ,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) :
    swapProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute swapProgram (ticks+1) s=some (callResult b next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length b hb,Nat.add_zero]
  have hEmbed := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [hStart,←program_at_call b next kernel hb hBlock] at hEmbed
  have hAt := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock,beforeBlocks_length b hb] at hAt
  change swapProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute swapProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem guard_instruction : swapProgram[address 1]?=
    some (.indexBranchLT 12304 12300 (address 2) (address 7)) := by
  rw [program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
  simp [block]

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted swapProgram s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

theorem program_at_advance : swapProgram=embedProgram (beforeBlocks 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks 6)
      (.indexAdd 12304 12304 12306 (address 1)) := by
  rw [program_split 6 (by decide)]
  simp only [embedProgram,block,beforeBlocks_length 6 (by decide)]

end NLAFFTClientBatchedCoreHalfSwapProgram
