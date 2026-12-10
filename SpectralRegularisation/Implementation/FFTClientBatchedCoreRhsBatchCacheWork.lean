module

/- Attributed source port of BatchedCoreRhsBatchCacheWork; original pinned source SHA256 303b2216b29544f133d97941040a5f5f16c4ea9e04220f30bf67a03c2766a310. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductCache NLAFFTClientBatchedCoreTwoProductBuffers
open NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchProgram

def Cached (L : Layout) (s : MachineState) : Prop := Base L s ∧ Buffers L s

theorem cached_transfer (L : Layout) (s t : MachineState) (h : Cached L s)
    (hi : ∀ i, 18000 ≤ i → i<18200 → t.indices i=s.indices i) : Cached L t := by
  constructor
  · apply base_transfer L s t h.1
    intro i hs
    exact hi i (by dsimp only [baseSlot] at hs;omega) (by dsimp only [baseSlot] at hs;omega)
  · apply buffers_transfer L s t h.2
    intro i hs
    exact hi i (by simp [bufferSlot] at hs;omega)
      (by simp [bufferSlot] at hs;omega)

theorem cached_run (L : Layout) (args : List Assignment) (s : MachineState) (h : Cached L s)
    (hw : ∀ a∈args, destination a<18000 ∨ 18200 ≤ destination a) : Cached L (run args s) := by
  apply cached_transfer L s _ h
  intro i hi hl
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

structure BatchReady (L : Layout) (start : ℕ) (s : MachineState) : Prop where
  cached : Cached L s
  start_eq : s.indices 22000=start
  count_eq : s.indices 22001=batchCount L start
  tile_eq : s.indices 22015=tileBase L
  stride_eq : s.indices 22016=L.beta*twicePrecision L
  cap_eq : s.indices 22017=L.channels*(L.beta*twicePrecision L)
  output_eq : s.indices 22020=L.output+2*(start*L.outputCount)
  zero_eq : s.indices 22030=0
  one_eq : s.indices 22031=1
  two_eq : s.indices 22032=2
  three_eq : s.indices 22033=3
  four_eq : s.indices 22034=4

theorem batch_transfer (L : Layout) (start : ℕ) (s t : MachineState) (h : BatchReady L start s)
    (hi : ∀ i, 18000 ≤ i → t.indices i=s.indices i) : BatchReady L start t := by
  refine ⟨cached_transfer L s t h.cached (fun i he _ => hi i he),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi 22000 (by omega)).trans h.start_eq
  · exact (hi 22001 (by omega)).trans h.count_eq
  · exact (hi 22015 (by omega)).trans h.tile_eq
  · exact (hi 22016 (by omega)).trans h.stride_eq
  · exact (hi 22017 (by omega)).trans h.cap_eq
  · exact (hi 22020 (by omega)).trans h.output_eq
  · exact (hi 22030 (by omega)).trans h.zero_eq
  · exact (hi 22031 (by omega)).trans h.one_eq
  · exact (hi 22032 (by omega)).trans h.two_eq
  · exact (hi 22033 (by omega)).trans h.three_eq
  · exact (hi 22034 (by omega)).trans h.four_eq

theorem batch_run (L : Layout) (start : ℕ) (args : List Assignment) (s : MachineState)
    (h : BatchReady L start s) (hw : ∀ a∈args, destination a<18000) : BatchReady L start (run args s) := by
  apply batch_transfer L start s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

theorem gather_inputs (L : Layout) (start : ℕ) (s : MachineState) (h : BatchReady L start s) :
    NLABatchedPolynomialWindowData.Inputs (gatherLayout L start (batchCount L start))
      (run gatherAssignments s) := by
  constructor <;> simp [gatherAssignments,run,applyAssignment,destination,value,gatherLayout,
    h.cached.1.channels_eq,h.cached.1.beta_eq,h.cached.1.twice_eq,h.cached.2.right_eq,
    h.start_eq,h.count_eq,h.stride_eq,h.cap_eq,h.tile_eq,h.zero_eq]

theorem product_inputs (L : Layout) (start : ℕ) (s : MachineState) (h : BatchReady L start s) :
    NLAFFTClientPolynomialTallSkinnyData.Inputs (productLayout L (batchCount L start))
      (run productAssignments s) := by
  constructor <;> simp [productAssignments,run,applyAssignment,destination,value,productLayout,
    h.cached.1.order_eq,h.cached.1.channels_eq,h.cached.1.twice_eq,h.cached.1.triple_eq,
    h.cached.1.arena_eq,h.cached.2.chunks_eq,h.cached.2.first_eq,h.cached.2.second_eq,
    h.count_eq,h.tile_eq,h.zero_eq]

theorem join_inputs (L : Layout) (start : ℕ) (s : MachineState) (h : BatchReady L start s) :
    NLABatchedPolynomialJoinData.Inputs (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start))
      (run NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments s) := by
  constructor <;> simp [NLAFFTClientBatchedCoreRhsBatchProgram.joinAssignments,run,applyAssignment,destination,value,
    NLAFFTClientBatchedCoreRhsBatchData.joinLayout,h.cached.1.triple_eq,h.cached.1.outputCount_eq,
    h.cached.1.precision_eq,h.cached.1.shift_eq,h.cached.2.chunks_eq,h.cached.2.second_eq,
    h.count_eq,h.output_eq,h.zero_eq]

end NLAFFTClientBatchedCoreRhsBatchCache
