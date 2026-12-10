module

/- Attributed source port of BatchedCoreLeafBatchCacheWork; original pinned source SHA256 051698dcf8053063a3dfb701bb31aa5265497d327bedc39ad2a11659a7c310b1. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchProgram

structure Cached (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 24000=L.order
  alpha_eq : s.indices 24001=L.alpha
  beta_eq : s.indices 24002=L.beta
  channels_eq : s.indices 24003=L.channels
  precision_eq : s.indices 24004=L.halfPrecision
  weightCount_eq : s.indices 24005=L.weightCount
  outputCount_eq : s.indices 24006=L.outputCount
  shift_eq : s.indices 24007=L.shift
  mode_eq : s.indices 24008=L.mode
  weights_eq : s.indices 24009=L.weights
  left_eq : s.indices 24010=L.left
  right_eq : s.indices 24011=L.right
  output_eq : s.indices 24012=L.output
  buffer_eq : s.indices 24013=L.buffer
  arena_eq : s.indices 24014=L.arena
  zero_eq : s.indices 24030=0
  one_eq : s.indices 24031=1
  two_eq : s.indices 24032=2

theorem cached_transfer (L : Layout) (s t : MachineState) (h : Cached L s)
    (hi : ∀ i, 24000 ≤ i → i < 24100 → t.indices i=s.indices i) : Cached L t := by
  constructor
  · exact (hi 24000 (by omega) (by omega)).trans h.order_eq
  · exact (hi 24001 (by omega) (by omega)).trans h.alpha_eq
  · exact (hi 24002 (by omega) (by omega)).trans h.beta_eq
  · exact (hi 24003 (by omega) (by omega)).trans h.channels_eq
  · exact (hi 24004 (by omega) (by omega)).trans h.precision_eq
  · exact (hi 24005 (by omega) (by omega)).trans h.weightCount_eq
  · exact (hi 24006 (by omega) (by omega)).trans h.outputCount_eq
  · exact (hi 24007 (by omega) (by omega)).trans h.shift_eq
  · exact (hi 24008 (by omega) (by omega)).trans h.mode_eq
  · exact (hi 24009 (by omega) (by omega)).trans h.weights_eq
  · exact (hi 24010 (by omega) (by omega)).trans h.left_eq
  · exact (hi 24011 (by omega) (by omega)).trans h.right_eq
  · exact (hi 24012 (by omega) (by omega)).trans h.output_eq
  · exact (hi 24013 (by omega) (by omega)).trans h.buffer_eq
  · exact (hi 24014 (by omega) (by omega)).trans h.arena_eq
  · exact (hi 24030 (by omega) (by omega)).trans h.zero_eq
  · exact (hi 24031 (by omega) (by omega)).trans h.one_eq
  · exact (hi 24032 (by omega) (by omega)).trans h.two_eq

theorem cached_run (L : Layout) (args : List Assignment) (s : MachineState) (h : Cached L s)
    (hw : ∀ a∈args,destination a<24000 ∨ 24100≤destination a) : Cached L (run args s) := by
  apply cached_transfer L s _ h
  intro i hi hl
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

theorem initialize_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    Cached L (run initializeAssignments s) ∧ (run initializeAssignments s).indices 24100=0 := by
  constructor
  · constructor <;> simp [initializeAssignments,rootAssignments,run,applyAssignment,destination,value,
      hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq]
  · simp [initializeAssignments,rootAssignments,run,applyAssignment,destination,value]

structure BatchReady (L : Layout) (start : ℕ) (s : MachineState) : Prop where
  cached : Cached L s
  start_eq : s.indices 24100=start
  count_eq : s.indices 24101=batchCount L start
  right_eq : s.indices 24114=L.right+2*(start*L.channels*twicePrecision L)
  output_eq : s.indices 24117=L.output+2*(start*L.outputCount)

theorem batch_transfer (L : Layout) (start : ℕ) (s t : MachineState) (h : BatchReady L start s)
    (hi : ∀ i, 24000 ≤ i → t.indices i=s.indices i) : BatchReady L start t := by
  refine ⟨cached_transfer L s t h.cached (fun i he _ => hi i he),?_,?_,?_,?_⟩
  · exact (hi 24100 (by omega)).trans h.start_eq
  · exact (hi 24101 (by omega)).trans h.count_eq
  · exact (hi 24114 (by omega)).trans h.right_eq
  · exact (hi 24117 (by omega)).trans h.output_eq

theorem batch_run (L : Layout) (start : ℕ) (args : List Assignment) (s : MachineState)
    (h : BatchReady L start s) (hw : ∀ a∈args,destination a<24000) :
    BatchReady L start (run args s) := by
  apply batch_transfer L start s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

theorem input_values (L : Layout) (start : ℕ) (s : MachineState) (h : BatchReady L start s) :
    Inputs (batchLayout L start (batchCount L start)) (run inputAssignments s) := by
  constructor <;> simp [inputAssignments,run,applyAssignment,destination,value,batchLayout,
    h.cached.order_eq,h.cached.alpha_eq,h.cached.channels_eq,h.cached.precision_eq,
    h.cached.weightCount_eq,h.cached.outputCount_eq,h.cached.shift_eq,h.cached.weights_eq,
    h.cached.left_eq,h.cached.buffer_eq,h.cached.arena_eq,h.cached.zero_eq,h.cached.one_eq,
    h.count_eq,h.right_eq,h.output_eq]

end NLAFFTClientBatchedCoreLeafBatchCache
