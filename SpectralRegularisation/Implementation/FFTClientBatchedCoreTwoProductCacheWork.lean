module

/- Attributed source port of BatchedCoreTwoProductCacheWork; original pinned source SHA256 c80e733ebb013fee1e40cbcbf34dad66d0a085a7beecce25f6c28e0487d5b666. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData

structure Base (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 18000=L.order
  alpha_eq : s.indices 18001=L.alpha
  beta_eq : s.indices 18002=L.beta
  channels_eq : s.indices 18003=L.channels
  precision_eq : s.indices 18004=L.halfPrecision
  weightCount_eq : s.indices 18005=L.weightCount
  outputCount_eq : s.indices 18006=L.outputCount
  shift_eq : s.indices 18007=L.shift
  mode_eq : s.indices 18008=L.mode
  weights_eq : s.indices 18009=L.weights
  left_eq : s.indices 18010=L.left
  right_eq : s.indices 18011=L.right
  output_eq : s.indices 18012=L.output
  buffer_eq : s.indices 18013=L.buffer
  arena_eq : s.indices 18014=L.arena
  twice_eq : s.indices 18016=twicePrecision L
  triple_eq : s.indices 18017=triplePrecision L
  weightSpan_eq : s.indices 18018=L.alpha*L.weightCount
  leftCells_eq : s.indices 18019=L.alpha*L.channels
  rightCells_eq : s.indices 18020=L.beta*L.channels
  leftStride_eq : s.indices 18021=L.channels*twicePrecision L
  leftSpan_eq : s.indices 18022=L.alpha*(L.channels*twicePrecision L)
  rightSpan_eq : s.indices 18023=L.beta*(L.channels*twicePrecision L)
  zero_eq : s.indices 18030=0
  one_eq : s.indices 18031=1
  two_eq : s.indices 18032=2
  three_eq : s.indices 18033=3

def baseSlot (i : ℕ) : Prop := (18000 ≤ i ∧ i ≤ 18014) ∨
  (18016 ≤ i ∧ i ≤ 18023) ∨ (18030 ≤ i ∧ i ≤ 18033)

theorem base_transfer (L : Layout) (s t : MachineState) (hc : Base L s)
    (hi : ∀ i, baseSlot i → t.indices i=s.indices i) : Base L t := by
  constructor
  · exact (hi 18000 (by simp [baseSlot])).trans hc.order_eq
  · exact (hi 18001 (by simp [baseSlot])).trans hc.alpha_eq
  · exact (hi 18002 (by simp [baseSlot])).trans hc.beta_eq
  · exact (hi 18003 (by simp [baseSlot])).trans hc.channels_eq
  · exact (hi 18004 (by simp [baseSlot])).trans hc.precision_eq
  · exact (hi 18005 (by simp [baseSlot])).trans hc.weightCount_eq
  · exact (hi 18006 (by simp [baseSlot])).trans hc.outputCount_eq
  · exact (hi 18007 (by simp [baseSlot])).trans hc.shift_eq
  · exact (hi 18008 (by simp [baseSlot])).trans hc.mode_eq
  · exact (hi 18009 (by simp [baseSlot])).trans hc.weights_eq
  · exact (hi 18010 (by simp [baseSlot])).trans hc.left_eq
  · exact (hi 18011 (by simp [baseSlot])).trans hc.right_eq
  · exact (hi 18012 (by simp [baseSlot])).trans hc.output_eq
  · exact (hi 18013 (by simp [baseSlot])).trans hc.buffer_eq
  · exact (hi 18014 (by simp [baseSlot])).trans hc.arena_eq
  · exact (hi 18016 (by simp [baseSlot])).trans hc.twice_eq
  · exact (hi 18017 (by simp [baseSlot])).trans hc.triple_eq
  · exact (hi 18018 (by simp [baseSlot])).trans hc.weightSpan_eq
  · exact (hi 18019 (by simp [baseSlot])).trans hc.leftCells_eq
  · exact (hi 18020 (by simp [baseSlot])).trans hc.rightCells_eq
  · exact (hi 18021 (by simp [baseSlot])).trans hc.leftStride_eq
  · exact (hi 18022 (by simp [baseSlot])).trans hc.leftSpan_eq
  · exact (hi 18023 (by simp [baseSlot])).trans hc.rightSpan_eq
  · exact (hi 18030 (by simp [baseSlot])).trans hc.zero_eq
  · exact (hi 18031 (by simp [baseSlot])).trans hc.one_eq
  · exact (hi 18032 (by simp [baseSlot])).trans hc.two_eq
  · exact (hi 18033 (by simp [baseSlot])).trans hc.three_eq

theorem setup_base (L : Layout) (s : MachineState) (h : Inputs L s) :
    Base L (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
    h.order_eq,h.alpha_eq,h.beta_eq,h.channels_eq,h.precision_eq,h.weightCount_eq,
    h.outputCount_eq,h.shift_eq,h.mode_eq,h.weights_eq,h.left_eq,h.right_eq,h.output_eq,
    h.buffer_eq,h.arena_eq,twicePrecision,triplePrecision]

end NLAFFTClientBatchedCoreTwoProductCache
