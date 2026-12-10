module

/- Attributed source port of BatchedCoreStoppedCacheWork; original pinned source SHA256 6f8f591ad3d540a155872cc3aaa4a37484292bcc9149360acb8676ed8e8cf5a1. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedData

structure RootCached (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 26000=L.order
  alpha_eq : s.indices 26001=L.alpha
  beta_eq : s.indices 26002=L.beta
  channels_eq : s.indices 26003=L.channels
  precision_eq : s.indices 26004=L.halfPrecision
  weightCount_eq : s.indices 26005=L.weightCount
  outputCount_eq : s.indices 26006=L.outputCount
  shift_eq : s.indices 26007=L.shift
  mode_eq : s.indices 26008=L.mode
  weights_eq : s.indices 26009=L.weights
  left_eq : s.indices 26010=L.left
  right_eq : s.indices 26011=L.right
  output_eq : s.indices 26012=L.output
  buffer_eq : s.indices 26013=L.buffer
  arena_eq : s.indices 26014=L.arena
  zero_eq : s.indices 26030=0
  one_eq : s.indices 26031=1
  two_eq : s.indices 26032=2
  slotWords_eq : s.indices 26042=slotWords L
  commonBuffer_eq : s.indices 26045=commonBuffer L
  leftWords_eq : s.indices 26050=leftWords L

structure Progress (L : Layout) (level g N shift vs ws : ℕ) (s : MachineState) : Prop where
  root : RootCached L s
  level_eq : s.indices 26020=level
  channels_eq : s.indices 26021=g
  precision_eq : s.indices 26022=N
  left_eq : s.indices 26023=vs
  right_eq : s.indices 26024=ws
  shift_eq : s.indices 26025=shift

theorem root_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    RootCached L (run rootAssignments s) := by
  constructor <;> simp [rootAssignments,run,applyAssignment,destination,value,
    hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
    hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
    hi.output_eq,hi.buffer_eq,hi.arena_eq,slotWords,commonBuffer,slotLeft,leftWords] <;> ring

theorem initial_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    Progress L 0 L.channels L.halfPrecision L.shift L.left L.right (run rootAssignments s) := by
  refine ⟨root_values L s hi,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [rootAssignments,run,applyAssignment,destination,value,
      hi.channels_eq,hi.precision_eq,hi.shift_eq,hi.left_eq,hi.right_eq]

def cacheAddresses : List ℕ := [26000,26001,26002,26003,26004,26005,26006,26007,26008,
  26009,26010,26011,26012,26013,26014,26020,26021,26022,26023,26024,26025,
  26030,26031,26032,26042,26045,26050]

theorem progress_transfer (L : Layout) (level g N shift vs ws : ℕ)
    (s t : MachineState) (h : Progress L level g N shift vs ws s)
    (hi : ∀ i∈cacheAddresses,t.indices i=s.indices i) :
    Progress L level g N shift vs ws t := by
  constructor
  · constructor
    · exact (hi _ (by decide)).trans h.root.order_eq
    · exact (hi _ (by decide)).trans h.root.alpha_eq
    · exact (hi _ (by decide)).trans h.root.beta_eq
    · exact (hi _ (by decide)).trans h.root.channels_eq
    · exact (hi _ (by decide)).trans h.root.precision_eq
    · exact (hi _ (by decide)).trans h.root.weightCount_eq
    · exact (hi _ (by decide)).trans h.root.outputCount_eq
    · exact (hi _ (by decide)).trans h.root.shift_eq
    · exact (hi _ (by decide)).trans h.root.mode_eq
    · exact (hi _ (by decide)).trans h.root.weights_eq
    · exact (hi _ (by decide)).trans h.root.left_eq
    · exact (hi _ (by decide)).trans h.root.right_eq
    · exact (hi _ (by decide)).trans h.root.output_eq
    · exact (hi _ (by decide)).trans h.root.buffer_eq
    · exact (hi _ (by decide)).trans h.root.arena_eq
    · exact (hi _ (by decide)).trans h.root.zero_eq
    · exact (hi _ (by decide)).trans h.root.one_eq
    · exact (hi _ (by decide)).trans h.root.two_eq
    · exact (hi _ (by decide)).trans h.root.slotWords_eq
    · exact (hi _ (by decide)).trans h.root.commonBuffer_eq
    · exact (hi _ (by decide)).trans h.root.leftWords_eq
  · exact (hi _ (by decide)).trans h.level_eq
  · exact (hi _ (by decide)).trans h.channels_eq
  · exact (hi _ (by decide)).trans h.precision_eq
  · exact (hi _ (by decide)).trans h.left_eq
  · exact (hi _ (by decide)).trans h.right_eq
  · exact (hi _ (by decide)).trans h.shift_eq

end NLAFFTClientBatchedCoreStoppedCache
