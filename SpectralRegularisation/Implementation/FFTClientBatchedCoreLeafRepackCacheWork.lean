module

/- Attributed source port of BatchedCoreLeafRepackCacheWork; original pinned source SHA256 ba43853491d40059f3eb2cb8fce049cb712671cf0ad568c9209a273179e71876. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafRepackProgram

structure RootCached (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 25000=L.order
  alpha_eq : s.indices 25001=L.alpha
  beta_eq : s.indices 25002=L.beta
  channels_eq : s.indices 25003=L.channels
  precision_eq : s.indices 25004=L.halfPrecision
  weightCount_eq : s.indices 25005=L.weightCount
  outputCount_eq : s.indices 25006=L.outputCount
  shift_eq : s.indices 25007=L.shift
  mode_eq : s.indices 25008=L.mode
  weights_eq : s.indices 25009=L.weights
  left_eq : s.indices 25010=L.left
  right_eq : s.indices 25011=L.right
  output_eq : s.indices 25012=L.output
  buffer_eq : s.indices 25013=L.buffer
  arena_eq : s.indices 25014=L.arena
  zero_eq : s.indices 25030=0
  one_eq : s.indices 25031=1
  two_eq : s.indices 25032=2
  four_eq : s.indices 25033=4

theorem root_transfer (L : Layout) (s t : MachineState) (h : RootCached L s)
    (hi : ∀ i,25000 ≤ i → i<25034 → t.indices i=s.indices i) : RootCached L t := by
  constructor
  · exact (hi 25000 (by omega) (by omega)).trans h.order_eq
  · exact (hi 25001 (by omega) (by omega)).trans h.alpha_eq
  · exact (hi 25002 (by omega) (by omega)).trans h.beta_eq
  · exact (hi 25003 (by omega) (by omega)).trans h.channels_eq
  · exact (hi 25004 (by omega) (by omega)).trans h.precision_eq
  · exact (hi 25005 (by omega) (by omega)).trans h.weightCount_eq
  · exact (hi 25006 (by omega) (by omega)).trans h.outputCount_eq
  · exact (hi 25007 (by omega) (by omega)).trans h.shift_eq
  · exact (hi 25008 (by omega) (by omega)).trans h.mode_eq
  · exact (hi 25009 (by omega) (by omega)).trans h.weights_eq
  · exact (hi 25010 (by omega) (by omega)).trans h.left_eq
  · exact (hi 25011 (by omega) (by omega)).trans h.right_eq
  · exact (hi 25012 (by omega) (by omega)).trans h.output_eq
  · exact (hi 25013 (by omega) (by omega)).trans h.buffer_eq
  · exact (hi 25014 (by omega) (by omega)).trans h.arena_eq
  · exact (hi 25030 (by omega) (by omega)).trans h.zero_eq
  · exact (hi 25031 (by omega) (by omega)).trans h.one_eq
  · exact (hi 25032 (by omega) (by omega)).trans h.two_eq
  · exact (hi 25033 (by omega) (by omega)).trans h.four_eq

theorem root_run (L : Layout) (args : List Assignment) (s : MachineState) (h : RootCached L s)
    (hw : ∀ a∈args,destination a<25000 ∨ 25034≤destination a) : RootCached L (run args s) := by
  apply root_transfer L s _ h
  intro i hi hl
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

theorem root_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    RootCached L (run rootAssignments s) := by
  constructor <;> simp [rootAssignments,run,applyAssignment,destination,value,
    hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
    hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
    hi.output_eq,hi.buffer_eq,hi.arena_eq]

structure Ready (L : Layout) (s : MachineState) : Prop where
  root : RootCached L s
  leftRows_eq : s.indices 25040=leftRows L
  rightRows_eq : s.indices 25041=rightRows L
  width_eq : s.indices 25042=twicePrecision L
  leftDestination_eq : s.indices 25045=leftDestination L
  rightDestination_eq : s.indices 25046=rightDestination L
  buffer_eq : s.indices 25049=leafBuffer L

theorem ready_transfer (L : Layout) (s t : MachineState) (h : Ready L s)
    (hi : ∀ i,25000 ≤ i → t.indices i=s.indices i) : Ready L t := by
  refine ⟨root_transfer L s t h.root (fun i he _ => hi i he),?_,?_,?_,?_,?_,?_⟩
  · exact (hi 25040 (by omega)).trans h.leftRows_eq
  · exact (hi 25041 (by omega)).trans h.rightRows_eq
  · exact (hi 25042 (by omega)).trans h.width_eq
  · exact (hi 25045 (by omega)).trans h.leftDestination_eq
  · exact (hi 25046 (by omega)).trans h.rightDestination_eq
  · exact (hi 25049 (by omega)).trans h.buffer_eq

theorem ready_run (L : Layout) (args : List Assignment) (s : MachineState) (h : Ready L s)
    (hw : ∀ a∈args,destination a<25000) : Ready L (run args s) := by
  apply ready_transfer L s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd:=hw a ha
  omega

theorem layout_values (L : Layout) (s : MachineState) (h : RootCached L s) :
    Ready L (run layoutAssignments s) := by
  refine ⟨root_run L layoutAssignments s h (by simp [layoutAssignments,destination]),?_,?_,?_,?_,?_,?_⟩ <;>
    simp [layoutAssignments,run,applyAssignment,destination,value,leftRows,rightRows,twicePrecision,
      leftDestination,rightDestination,leafBuffer,h.alpha_eq,h.beta_eq,h.channels_eq,h.precision_eq,
      h.buffer_eq,h.zero_eq,h.one_eq,h.two_eq,h.four_eq,Nat.mul_assoc] <;> ring

theorem return_values (L : Layout) (s : MachineState) (h : Ready L s) :
    Inputs (leafLayout L) (run returnAssignments s) := by
  constructor <;> simp [returnAssignments,run,applyAssignment,destination,value,leafLayout,
    h.root.order_eq,h.root.alpha_eq,h.root.beta_eq,h.root.channels_eq,h.root.precision_eq,
    h.root.weightCount_eq,h.root.outputCount_eq,h.root.shift_eq,h.root.weights_eq,h.root.output_eq,
    h.root.arena_eq,h.root.zero_eq,h.root.one_eq,h.leftDestination_eq,h.rightDestination_eq,h.buffer_eq]

end NLAFFTClientBatchedCoreLeafRepackCache
