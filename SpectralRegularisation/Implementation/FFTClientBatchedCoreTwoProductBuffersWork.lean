module

/- Attributed source port of BatchedCoreTwoProductBuffersWork; original pinned source SHA256 4b25abfd124c7ccee5cfad22c0153f0bb16b8d68f26e0feac57b28ee8f3a5b5a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductBuffers
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductCache

structure Buffers (L : Layout) (s : MachineState) : Prop where
  chunks_eq : s.indices 18015=chunks L
  weight_eq : s.indices 18040=weightBase L
  left_eq : s.indices 18044=leftBase L
  right_eq : s.indices 18047=rightBase L
  first_eq : s.indices 18051=firstBase L
  second_eq : s.indices 18057=secondBase L
  end_eq : s.indices 18061=bufferEnd L

def bufferSlot (i : ℕ) : Prop := i ∈ [18015, 18040, 18044, 18047, 18051, 18057, 18061]

theorem buffers_transfer (L : Layout) (s t : MachineState) (hb : Buffers L s)
    (hi : ∀ i, bufferSlot i → t.indices i=s.indices i) : Buffers L t := by
  constructor
  · exact (hi 18015 (by simp [bufferSlot])).trans hb.chunks_eq
  · exact (hi 18040 (by simp [bufferSlot])).trans hb.weight_eq
  · exact (hi 18044 (by simp [bufferSlot])).trans hb.left_eq
  · exact (hi 18047 (by simp [bufferSlot])).trans hb.right_eq
  · exact (hi 18051 (by simp [bufferSlot])).trans hb.first_eq
  · exact (hi 18057 (by simp [bufferSlot])).trans hb.second_eq
  · exact (hi 18061 (by simp [bufferSlot])).trans hb.end_eq

theorem buffer_values (L : Layout) (s : MachineState) (hc : Base L s) (hChunks : s.indices 1611=chunks L) :
    Buffers L (run bufferAssignments s) := by
  constructor <;> simp [bufferAssignments,run,applyAssignment,destination,value,
    hc.buffer_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.twice_eq,hc.triple_eq,
    hc.leftCells_eq,hc.zero_eq,hc.two_eq,hChunks,weightBase,leftBase,rightBase,firstBase,secondBase,bufferEnd]

structure Choice (L : Layout) (s : MachineState) : Prop where
  rightCount_eq : s.indices 18024=rightCount L
  firstRows_eq : s.indices 18025=firstRows L
  firstInner_eq : s.indices 18026=firstInner L
  firstCols_eq : s.indices 18027=firstCols L
  firstKeep_eq : s.indices 18028=firstKeep L
  secondCount_eq : s.indices 18029=secondCount L
  secondKeep_eq : s.indices 18034=secondKeep L
  firstLeft_eq : s.indices 18065=firstLeft L
  firstRight_eq : s.indices 18066=firstRight L
  secondLeft_eq : s.indices 18067=secondLeft L
  secondRight_eq : s.indices 18068=secondRight L
  secondInner_eq : s.indices 18069=secondInner L

theorem choice_transfer (L : Layout) (s t : MachineState) (hc : Choice L s)
    (hi : ∀ i, 18000 ≤ i → t.indices i=s.indices i) : Choice L t := by
  constructor
  · exact (hi 18024 (by omega)).trans hc.rightCount_eq
  · exact (hi 18025 (by omega)).trans hc.firstRows_eq
  · exact (hi 18026 (by omega)).trans hc.firstInner_eq
  · exact (hi 18027 (by omega)).trans hc.firstCols_eq
  · exact (hi 18028 (by omega)).trans hc.firstKeep_eq
  · exact (hi 18029 (by omega)).trans hc.secondCount_eq
  · exact (hi 18034 (by omega)).trans hc.secondKeep_eq
  · exact (hi 18065 (by omega)).trans hc.firstLeft_eq
  · exact (hi 18066 (by omega)).trans hc.firstRight_eq
  · exact (hi 18067 (by omega)).trans hc.secondLeft_eq
  · exact (hi 18068 (by omega)).trans hc.secondRight_eq
  · exact (hi 18069 (by omega)).trans hc.secondInner_eq

theorem lower_values (L : Layout) (s : MachineState) (hc : Base L s) (hb : Buffers L s) (hMode : L.mode=0) :
    Choice L (run lowerAssignments s) := by
  constructor <;> simp [lowerAssignments,run,applyAssignment,destination,value,
    hc.zero_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.twice_eq,hc.triple_eq,
    hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,
    rightCount,firstRows,firstInner,firstCols,firstKeep,secondCount,secondKeep,firstLeft,firstRight,secondLeft,secondRight,secondInner,hMode]

theorem leaf_values (L : Layout) (s : MachineState) (hc : Base L s) (hb : Buffers L s) (hMode : L.mode≠0) :
    Choice L (run leafAssignments s) := by
  constructor <;> simp [leafAssignments,run,applyAssignment,destination,value,
    hc.zero_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.twice_eq,hc.triple_eq,
    hb.chunks_eq,hb.weight_eq,hb.left_eq,hb.right_eq,hb.first_eq,hb.second_eq,
    rightCount,firstRows,firstInner,firstCols,firstKeep,secondCount,secondKeep,firstLeft,firstRight,secondLeft,secondRight,secondInner,hMode]

theorem buffers_run (L : Layout) (args : List Assignment) (s : MachineState) (hb : Buffers L s)
    (hKeeps : ∀ a∈args, ¬bufferSlot (destination a)) : Buffers L (run args s) := by
  apply buffers_transfer L s _ hb
  intro i hi
  apply run_index_outside
  intro a ha heq
  apply hKeeps a ha
  simpa only [←heq] using hi

def Ready (L : Layout) (s : MachineState) : Prop := Base L s ∧ Buffers L s ∧ Choice L s

end NLAFFTClientBatchedCoreTwoProductBuffers
