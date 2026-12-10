module

/- Attributed source port of BatchedCoreCrossPackingProgramWork; original pinned source SHA256 10d666d8cc7931ffec18cf1327f5c9b308204be1e10a9064940c03fb4bcfdb1d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapCoefficientWork

@[expose] public section

/-! One fixed runtime cross-channel packer: inputs0/1=V/W rows,2=channels,
3=half precision,15/16=ordinary V/W arrays,17/18=disjoint V/W outputs.
V is copied in its existing interleaved low/high order; W halves are exchanged. -/
noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 12513 0,.add 12500 0 12513,.add 12501 1 12513,
  .add 12502 2 12513,.add 12503 3 12513,
  .add 12504 15 12513,.add 12505 16 12513,.add 12506 17 12513,.add 12507 18 12513,
  .mul 12508 12500 12502,.mul 12509 12501 12502,
  .add 12514 12503 12503,.add 12515 12514 12514,
  .mul 12510 12508 12515,.mul 12511 12509 12515,.add 12512 12502 12502]

def copyAssignments : List Assignment := [
  .add 0 12510 12513,.add 15 12504 12513,.add 16 12506 12513]

def swapAssignments : List Assignment := [
  .add 0 12509 12513,.add 1 12503 12513,.add 15 12505 12513,.add 16 12507 12513]

def returnAssignments : List Assignment := [
  .add 0 12500 12513,.add 1 12501 12513,.add 2 12512 12513,
  .add 3 12503 12513,.add 15 12506 12513,.add 16 12507 12513]

def blockLengths : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,
  (NLANaturalIndexCode.program copyAssignments).length,copyWordsProgram.length,
  (NLANaturalIndexCode.program swapAssignments).length,
  NLAFFTClientBatchedCoreHalfSwapProgram.swapProgram.length,
  (NLANaturalIndexCode.program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => call 1 2 (NLANaturalIndexCode.program copyAssignments)
  | 2 => call 2 3 copyWordsProgram
  | 3 => call 3 4 (NLANaturalIndexCode.program swapAssignments)
  | 4 => call 4 5 NLAFFTClientBatchedCoreHalfSwapProgram.swapProgram
  | 5 => call 5 6 (NLANaturalIndexCode.program returnAssignments)
  | _ => [.halt]

def packingProgram : Program := (List.range 7).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 7).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<7) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<7) :
    packingProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [packingProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<7) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,blockLengths,block,call,List.range_succ,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) :
    packingProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute packingProgram (ticks+1) s=some (callResult b next result) := by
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
  change packingProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute packingProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 6) :
    Halted packingProgram s := by
  rw [Halted,hpc,program_split 6 (by decide),←beforeBlocks_length 6 (by decide)]
  simp [block]

end NLAFFTClientBatchedCoreCrossPackingProgram
