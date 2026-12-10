module

/- Attributed source port of BatchedCoreSharedLowerCodeWork; original pinned source SHA256 81320f81b973172ddf1d79b82a9d3b8b8b67ac762691c4a9a594b3f327206de7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreSharedLowerProgramWork

@[expose] public section

/-! Relocation architecture reused from the checked rectangular grid;
new decompositions for the actual two-product controller. -/
noncomputable section
namespace NLAFFTClientBatchedCoreSharedLowerCode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedCoreSharedLowerProgram
variable {q R : ℕ}

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 3).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 3).drop (b+1)).flatMap (block K scheme)

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address K scheme b) s with pc:=address K scheme next}

theorem block_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 3) :
    (block K scheme b).length=(blockLengths K scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 3) :
    sharedLowerProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b := by
  interval_cases b <;>
    simp [sharedLowerProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 3) :
    (beforeBlocks K scheme b).length=address K scheme b := by
  have hLengths : (List.range 3).map (fun i => (block K scheme i).length)=blockLengths K scheme := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 3) (hBlock : block K scheme b=call K scheme b next kernel) :
    sharedLowerProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K scheme b hb]

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 3) (hBlock : block K scheme b=call K scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (sharedLowerProgram K scheme) (ticks+1) s=some (callResult K scheme b next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks K scheme b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length K scheme b hb,Nat.add_zero]
  have hEmbed:=embedProgram_execute (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) ticks source result he
  rw [hStart,←program_at_call K scheme b next kernel hb hBlock] at hEmbed
  have hAt:=embedProgram_halt_target (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) result hh
  rw [←program_at_call K scheme b next kernel hb hBlock,beforeBlocks_length K scheme b hb] at hAt
  change (sharedLowerProgram K scheme)[address K scheme b+result.pc]?=
    some (.copy 0 0 (address K scheme next)) at hAt
  have hStep : execute (sharedLowerProgram K scheme) 1 (relocateState (address K scheme b) result)=
      some (callResult K scheme b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K scheme b hb] using hStep

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address K scheme 2) : Halted (sharedLowerProgram K scheme) s := by
  rw [Halted,hpc,program_split K scheme 2 (by decide),←beforeBlocks_length K scheme 2 (by decide)]
  simp [block]


end NLAFFTClientBatchedCoreSharedLowerCode
