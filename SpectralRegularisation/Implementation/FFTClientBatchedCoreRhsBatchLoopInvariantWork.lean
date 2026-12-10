module

/- Attributed source port of BatchedCoreRhsBatchLoopInvariantWork; original pinned source SHA256 ee4afbef971d7026864b3951c488f5fd33c94fd1e701a2d256cea6068a5ba010. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchLoopDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchAlgebraFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchLoopInvariant
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchCache
open NLAFFTClientBatchedCoreRhsBatchAlgebra NLAFFTClientBatchedCoreRhsBatchAlgebraFrame NLAFFTClientBatchedCoreRhsBatchLoopData

def outputValue (L : Layout) (memory : ℕ → ℝ) (col k : ℕ) : ℂ :=
  NLAPolynomialDegree.readComplex memory L.output (col*L.outputCount+k)

def MemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z, (z<tileBase L ∨ bufferEnd L ≤ z) →
    (z<L.output ∨ L.output+2*(L.beta*L.outputCount) ≤ z) →
    (z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L L.channels) ≤ z) →
      memory z=initial z

structure Invariant (K q R : ℕ) (L : Layout) (initial : MachineState) (done : ℕ) (s : MachineState) : Prop where
  cached : Cached L s
  start_eq : s.indices 22000=batchStart L done
  memoryPrefix : ∀ z,z<tileBase L → s.memory z=initial.memory z
  output : ∀ col<L.beta,∀ k<L.outputCount,outputValue L s.memory col k=
    outputValue L initial.memory col k+
      if col<batchStart L done then (batchContribution L 0 L.beta initial.memory col).coeff k else 0
  memoryFrame : MemoryFrame K q R L initial.memory s.memory
  indexFrame : ∀ i,22100 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem invariant_transfer (K q R : ℕ) (L : Layout) (initial s t : MachineState) (done : ℕ)
    (h : Invariant K q R L initial done s) (hi : t.indices=s.indices)
    (hm : t.memory=s.memory) (hr : t.registers=s.registers) : Invariant K q R L initial done t := by
  refine ⟨cached_transfer L s t h.cached (fun i _ _ => congrFun hi i),?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun hi 22000).trans h.start_eq
  · simpa only [hm] using h.memoryPrefix
  · simpa only [hm] using h.output
  · simpa only [hm] using h.memoryFrame
  · intro i his
    exact (congrFun hi i).trans (h.indexFrame i his)
  · intro i his
    exact (congrFun hr i).trans (h.realFrame i his)

theorem output_unchanged (K q R : ℕ) (L : Layout) (start : ℕ) (initial memory : ℕ → ℝ)
    (hFrame : NLAFFTClientBatchedCoreRhsBatchExecution.MemoryFrame K q R L start initial memory)
    (v : NLAFFTClientBatchedCoreRhsBatchLoopData.Valid L)
    (col k : ℕ) (hc : col<L.beta) (hk : k<L.outputCount)
    (hOutside : col<start ∨ start+batchCount L start ≤ col) :
    outputValue L memory col k=outputValue L initial col k := by
  have hWord (bit : ℕ) (hBit : bit<2) :
      memory (L.output+2*(col*L.outputCount+k)+bit)=initial (L.output+2*(col*L.outputCount+k)+bit) := by
    have hLow : L.output ≤ L.output+2*(col*L.outputCount+k)+bit := by omega
    have hMul:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.beta by omega)
    have hUp : L.output+2*(col*L.outputCount+k)+bit<L.output+2*(L.beta*L.outputCount) := by
      nlinarith only [hMul,hk,hBit]
    apply hFrame _ (Or.inr (v.buffers_before.trans hLow)) ?_
      (Or.inl (lt_of_lt_of_le hUp v.accumulator_before_arena))
    rcases hOutside with hl|hl
    · have h:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ start by omega)
      left
      change L.output+2*(col*L.outputCount+k)+bit<L.output+2*(start*L.outputCount)
      nlinarith only [h,hk,hBit]
    · have h:=Nat.mul_le_mul_right L.outputCount hl
      right
      dsimp only [NLABatchedPolynomialJoinData.outputEnd,NLABatchedPolynomialJoinData.outputWords,
        NLABatchedPolynomialJoinData.outputCoefficients,NLAFFTClientBatchedCoreRhsBatchData.joinLayout]
      nlinarith only [h,Nat.zero_le k,Nat.zero_le bit]
  apply Complex.ext
  · exact hWord 0 (by decide)
  · exact hWord 1 (by decide)

theorem invariant_step (K q R : ℕ) (L : Layout) (initial s t : MachineState) (done : ℕ)
    (v : NLAFFTClientBatchedCoreRhsBatchLoopData.Valid L) (hd : done<batches L)
    (h : Invariant K q R L initial done s)
    (hc : Cached L t) (hs : t.indices 22000=batchStart L done+batchCount L (batchStart L done))
    (hu : NLAFFTClientBatchedCoreRhsBatchExecution.Updated L (batchStart L done) s.memory t.memory)
    (hp : ∀ z,z<tileBase L → t.memory z=s.memory z)
    (hm : NLAFFTClientBatchedCoreRhsBatchExecution.MemoryFrame K q R L (batchStart L done) s.memory t.memory)
    (hi : ∀ i,22100 ≤ i → t.indices i=s.indices i)
    (hr : ∀ i,32 ≤ i → t.registers i=s.registers i) :
    Invariant K q R L initial (done+1) t := by
  have hStart:=batchStart_before L done v.channels_pos hd
  have hAdvance:=batchStart_advance L done
  have hCropped:=count_cropped L (batchStart L done) (Nat.le_of_lt hStart.2)
  refine ⟨hc,hs.trans hAdvance,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (hp z hz).trans (h.memoryPrefix z hz)
  · intro col hcol k hk
    by_cases hBefore : col<batchStart L done
    · rw [output_unchanged K q R L (batchStart L done) s.memory t.memory hm v col k hcol hk (Or.inl hBefore),
        h.output col hcol k hk,if_pos hBefore,
        if_pos (show col<batchStart L (done+1) by omega)]
    · by_cases hNext : col<batchStart L (done+1)
      · have hLocal : col-batchStart L done<batchCount L (batchStart L done) := by omega
        have hAdd : batchStart L done+(col-batchStart L done)=col := by omega
        have ha:=hu (col-batchStart L done) hLocal k hk
        rw [output_start_shift,output_start_shift,
          contribution_prefix L (batchStart L done) (batchCount L (batchStart L done)) initial.memory s.memory h.memoryPrefix,
          contribution_start_shift,hAdd] at ha
        change outputValue L t.memory col k=outputValue L s.memory col k+
          (batchContribution L 0 L.beta initial.memory col).coeff k at ha
        rw [ha,h.output col hcol k hk,if_neg hBefore,if_pos hNext,add_zero]
      · rw [output_unchanged K q R L (batchStart L done) s.memory t.memory hm v col k hcol hk
          (Or.inr (show batchStart L done+batchCount L (batchStart L done) ≤ col by omega)),
          h.output col hcol k hk,if_neg hBefore,if_neg hNext]
  · intro z hzB hzO hzA
    have hzO' : z<(NLAFFTClientBatchedCoreRhsBatchData.joinLayout L (batchStart L done)
        (batchCount L (batchStart L done))).output ∨
        NLABatchedPolynomialJoinData.outputEnd (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L (batchStart L done)
          (batchCount L (batchStart L done))) ≤ z := by
      rcases hzO with hz|hz
      · exact Or.inl (lt_of_lt_of_le hz (Nat.le_add_right _ _))
      · exact Or.inr ((join_output_cropped L (batchStart L done) (batchCount L (batchStart L done)) hCropped).trans hz)
    have hzA' : z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R
        (productLayout L (batchCount L (batchStart L done))) ≤ z := by
      rwa [arenaEnd_count]
    exact (hm z hzB hzO' hzA').trans (h.memoryFrame z hzB hzO hzA)
  · intro i his
    exact (hi i his).trans (h.indexFrame i his)
  · intro i his
    exact (hr i his).trans (h.realFrame i his)

end NLAFFTClientBatchedCoreRhsBatchLoopInvariant
