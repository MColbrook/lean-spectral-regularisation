module

/- Attributed source port of BatchedCoreFirstKernelCodeWork; original pinned source SHA256 8c4eca10f01820ad6c0a56ac8bb407f0b817155002c0249abf6f60efece12567. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductCodeWork

@[expose] public section

/-! A genuinely closed first-product kernel, reusing the exact first15 blocks
of Core65 and replacing the following block by a fetched halt. The call proofs
reuse the author's checked Core65 relocation architecture with zero new paper
mathematics credit. -/
noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedCoreTwoProductProgram
variable {q R : ℕ}

abbrev beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  NLAFFTClientBatchedCoreTwoProductCode.beforeBlocks K scheme b

abbrev callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  NLAFFTClientBatchedCoreTwoProductCode.callResult K scheme b next s

def firstKernelProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  beforeBlocks K scheme 15++[.halt]

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  (((List.range 15).drop (b+1)).flatMap (block K scheme))++[.halt]

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<15) :
    (beforeBlocks K scheme b).length=address K scheme b :=
  NLAFFTClientBatchedCoreTwoProductCode.beforeBlocks_length K scheme b (by omega)

theorem firstKernelProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (firstKernelProgram K scheme).length=address K scheme 15+1 := by
  simp only [firstKernelProgram,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    NLAFFTClientBatchedCoreTwoProductCode.beforeBlocks_length K scheme 15 (by decide)]

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<15) :
    firstKernelProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b := by
  interval_cases b <;>
    simp [firstKernelProgram,beforeBlocks,NLAFFTClientBatchedCoreTwoProductCode.beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b<15) (hBlock : block K scheme b=call K scheme b next kernel) :
    firstKernelProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K scheme b hb]

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b<15) (hBlock : block K scheme b=call K scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (firstKernelProgram K scheme) (ticks+1) s=some (callResult K scheme b next result) := by
  let source : MachineState:={s with pc:=0}
  have hStart : relocateState (beforeBlocks K scheme b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length K scheme b hb,Nat.add_zero]
  have hEmbed:=embedProgram_execute (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) ticks source result he
  rw [hStart,←program_at_call K scheme b next kernel hb hBlock] at hEmbed
  have hAt:=embedProgram_halt_target (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) result hh
  rw [←program_at_call K scheme b next kernel hb hBlock,beforeBlocks_length K scheme b hb] at hAt
  change (firstKernelProgram K scheme)[address K scheme b+result.pc]?=some (.copy 0 0 (address K scheme next)) at hAt
  have hStep : execute (firstKernelProgram K scheme) 1 (relocateState (address K scheme b) result)=
      some (callResult K scheme b next result) := by
    simp [execute,step,hAt,callResult,NLAFFTClientBatchedCoreTwoProductCode.callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K scheme b hb] using hStep

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address K scheme 15) : Halted (firstKernelProgram K scheme) s := by
  rw [Halted,hpc,firstKernelProgram,
    ←NLAFFTClientBatchedCoreTwoProductCode.beforeBlocks_length K scheme 15 (by decide)]
  simp only [beforeBlocks,List.getElem?_append_right,le_refl,Nat.sub_self,List.getElem?_cons_zero]

end NLAFFTClientBatchedCoreFirstKernelCode
