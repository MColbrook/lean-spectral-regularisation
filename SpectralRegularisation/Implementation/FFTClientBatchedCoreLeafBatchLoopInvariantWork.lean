module

/- Attributed source port of BatchedCoreLeafBatchLoopInvariantWork; original pinned source SHA256 7d8910a86da00ef4ca61a050a06af4b43ab696a98dbc4e08bcfdd7ad42fc3e60. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchLoopInvariant
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchCache
open NLAFFTClientBatchedCoreLeafBatchAlgebra NLAFFTClientBatchedCoreLeafBatchLoopData NLAFFTClientBatchedCoreLeafSourceAlgebra

def outputValue (L : Layout) (memory : ℕ → ℝ) (col k : ℕ) : ℂ :=
  NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) memory col k

structure Invariant (K q R : ℕ) (L : Layout) (initial : MachineState) (done : ℕ) (s : MachineState) : Prop where
  cached : Cached L s
  start_eq : s.indices 24100=batchStart L done
  memoryPrefix : ∀ z,z<L.buffer → s.memory z=initial.memory z
  output : ∀ col : Fin L.beta,∀ k<L.outputCount,outputValue L s.memory col.val k=
    outputValue L initial.memory col.val k+
      if col.val<batchStart L done then (sourceLeaf L initial.memory col).coeff k else 0
  memoryFrame : MemoryFrame K q R L initial.memory s.memory
  indexFrame : ∀ i,24200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem invariant_transfer (K q R : ℕ) (L : Layout) (initial s t : MachineState) (done : ℕ)
    (h : Invariant K q R L initial done s) (hi : t.indices=s.indices)
    (hm : t.memory=s.memory) (hr : t.registers=s.registers) : Invariant K q R L initial done t := by
  refine ⟨cached_transfer L s t h.cached (fun i _ _ => congrFun hi i),?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun hi 24100).trans h.start_eq
  · simpa only [hm] using h.memoryPrefix
  · simpa only [hm] using h.output
  · simpa only [hm] using h.memoryFrame
  · intro i his
    exact (congrFun hi i).trans (h.indexFrame i his)
  · intro i his
    exact (congrFun hr i).trans (h.realFrame i his)

theorem output_unchanged (K q R : ℕ) (L : Layout) (start : ℕ) (initial memory : ℕ → ℝ)
    (hf : NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R
      (batchLayout L start (batchCount L start)) initial memory)
    (v : RootValid L) (col k : ℕ) (hc : col<L.beta) (hk : k<L.outputCount)
    (hOutside : col<start ∨ start+batchCount L start≤col) :
    outputValue L memory col k=outputValue L initial col k := by
  have hWord (bit : ℕ) (hBit : bit<2) :
      memory (L.output+2*(col*L.outputCount+k)+bit)=initial (L.output+2*(col*L.outputCount+k)+bit) := by
    have hLow : L.output≤L.output+2*(col*L.outputCount+k)+bit := by omega
    have hMul:=Nat.mul_le_mul_right L.outputCount (show col+1≤L.beta by omega)
    have hUp : L.output+2*(col*L.outputCount+k)+bit<L.output+2*(L.beta*L.outputCount) := by
      nlinarith only [hMul,hk,hBit]
    apply hf _ (Or.inr ((bufferEnd_le_capacity L start (batchCount L start) (count_bounds L start).1).trans
      (v.buffers_before.trans hLow))) ?_ (Or.inl (lt_of_lt_of_le hUp v.accumulator_before_arena))
    rcases hOutside with hl|hl
    · have h:=Nat.mul_le_mul_right L.outputCount (show col+1≤start by omega)
      left
      change L.output+2*(col*L.outputCount+k)+bit<L.output+2*(start*L.outputCount)
      nlinarith only [h,hk,hBit]
    · have h:=Nat.mul_le_mul_right L.outputCount hl
      right
      dsimp only [NLABatchedPolynomialJoinData.outputEnd,NLABatchedPolynomialJoinData.outputWords,
        NLABatchedPolynomialJoinData.outputCoefficients,joinLayout,batchLayout]
      nlinarith only [h,Nat.zero_le k,Nat.zero_le bit]
  apply Complex.ext
  · exact hWord 0 (by decide)
  · exact hWord 1 (by decide)

theorem invariant_step (K q R : ℕ) (L : Layout) (initial s t : MachineState) (done : ℕ)
    (v : RootValid L) (hd : done<batches L) (h : Invariant K q R L initial done s)
    (hc : Cached L t) (hs : t.indices 24100=batchStart L done+batchCount L (batchStart L done))
    (hu : ∀ col : Fin (batchCount L (batchStart L done)),∀ k<L.outputCount,
      NLAFFTClientBatchedPolynomialJoinGeometry.outputValue
        (joinLayout (batchLayout L (batchStart L done) (batchCount L (batchStart L done)))) t.memory col.val k=
      NLAFFTClientBatchedPolynomialJoinGeometry.outputValue
        (joinLayout (batchLayout L (batchStart L done) (batchCount L (batchStart L done)))) s.memory col.val k+
      (sourceLeaf (batchLayout L (batchStart L done) (batchCount L (batchStart L done))) s.memory col).coeff k)
    (hp : ∀ z,z<L.buffer → t.memory z=s.memory z)
    (hm : NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R
      (batchLayout L (batchStart L done) (batchCount L (batchStart L done))) s.memory t.memory)
    (hi : ∀ i,24200 ≤ i → t.indices i=s.indices i)
    (hr : ∀ i,32 ≤ i → t.registers i=s.registers i) : Invariant K q R L initial (done+1) t := by
  have hBefore:=batchStart_before L done v.order_pos hd
  have hAdvance:=batchStart_advance L done
  have hCropped:=count_cropped L (batchStart L done) (Nat.le_of_lt hBefore.2)
  refine ⟨hc,hs.trans hAdvance,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (hp z hz).trans (h.memoryPrefix z hz)
  · intro col k hk
    by_cases hOld : col.val<batchStart L done
    · rw [output_unchanged K q R L (batchStart L done) s.memory t.memory hm v col.val k col.isLt hk (Or.inl hOld),
        h.output col k hk,if_pos hOld,if_pos (show col.val<batchStart L (done+1) by omega)]
    · by_cases hNext : col.val<batchStart L (done+1)
      · have hLocal : col.val-batchStart L done<batchCount L (batchStart L done) := by omega
        have hAdd : batchStart L done+(col.val-batchStart L done)=col.val := by omega
        let localCol : Fin (batchCount L (batchStart L done)):=⟨col.val-batchStart L done,hLocal⟩
        have ha:=hu localCol k hk
        rw [output_start_shift,output_start_shift,sourceLeaf_start_shift L s.memory _ _ hCropped localCol,
          sourceLeaf_prefix L initial.memory s.memory v h.memoryPrefix] at ha
        have hFin : (⟨batchStart L done+localCol.val,by omega⟩:Fin L.beta)=col := by
          apply Fin.ext
          exact hAdd
        rw [hFin] at ha
        change outputValue L t.memory (batchStart L done+localCol.val) k=
          outputValue L s.memory (batchStart L done+localCol.val) k+(sourceLeaf L initial.memory col).coeff k at ha
        change col.val-batchStart L done<batchCount L (batchStart L done) at hLocal
        change outputValue L t.memory col.val k=outputValue L initial.memory col.val k+_
        have hAdd' : batchStart L done+localCol.val=col.val :=hAdd
        rw [hAdd'] at ha
        rw [ha,h.output col k hk,if_neg hOld,if_pos hNext,add_zero]
      · rw [output_unchanged K q R L (batchStart L done) s.memory t.memory hm v col.val k col.isLt hk
          (Or.inr (show batchStart L done+batchCount L (batchStart L done)≤col.val by omega)),
          h.output col k hk,if_neg hOld,if_neg hNext]
  · intro z hzB hzO hzA
    exact (batch_frame K q R L (batchStart L done) (Nat.le_of_lt hBefore.2) s.memory t.memory hm z hzB hzO hzA).trans
      (h.memoryFrame z hzB hzO hzA)
  · intro i his
    exact (hi i his).trans (h.indexFrame i his)
  · intro i his
    exact (hr i his).trans (h.realFrame i his)

end NLAFFTClientBatchedCoreLeafBatchLoopInvariant
