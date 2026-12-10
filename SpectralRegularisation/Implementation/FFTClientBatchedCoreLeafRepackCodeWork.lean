module

/- Attributed source port of BatchedCoreLeafRepackCodeWork; original pinned source SHA256 af4b80752b1f30326648c2829f655986b3def16c29ea86ce6b9d5889f6e62d76. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackCode
open DeterministicSpectralRegularisation NLAFFTClientBatchedCoreLeafRepackProgram

def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<8) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<8) :
    repackProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [repackProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<8) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,blockLengths,block,call,List.range_succ,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) :
    repackProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hpc : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute repackProgram (ticks+1) s=some (callResult b next result) := by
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
  change repackProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at hAt
  have hStep : execute repackProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length b hb] using hStep

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted repackProgram s := by
  rw [Halted,hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simp [block]

end NLAFFTClientBatchedCoreLeafRepackCode
