module

/- Attributed source port of BatchedCoreStoppedZeroSetupWork; original pinned source SHA256 a2175dae8b243ab2b6f873c163e5c252af0b797b971e0b0ec05a28c21d146cf9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedAllocatedExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRowPaddingWork

@[expose] public section

/-! Fixed ordinary-word setup for actual accumulator initialization. It
calls the existing zero-filling window program with zero source length;
no initialized output words or mask are assumed. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedZeroSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCache

def zeroAssignments : List Assignment := [
  .add 0 26002 26030,.add 1 26002 26030,.literal 2 1,.literal 3 0,
  .add 4 26006 26030,.literal 5 0,.literal 6 0,.literal 7 0,.literal 8 0,
  .literal 9 0,.literal 10 1,.literal 11 0,.literal 15 0,.add 16 26012 26030]

def restoreAssignments : List Assignment := [
  .add 0 26000 26030,.add 1 26001 26030,.add 2 26002 26030,
  .add 3 26003 26030,.add 4 26004 26030,.add 5 26005 26030,
  .add 6 26006 26030,.add 7 26007 26030,.add 8 26008 26030,
  .add 15 26009 26030,.add 16 26010 26030,.add 17 26011 26030,
  .add 18 26012 26030,.add 19 26013 26030,.add 20 26014 26030]

theorem assignment_lengths : zeroAssignments.length=14 ∧ restoreAssignments.length=15 := by decide

theorem cache_transfer (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (s t : MachineState)
    (hc : RootCached L s) (hi : ∀ i,26000 ≤ i → t.indices i=s.indices i) : RootCached L t := by
  constructor
  · exact (hi 26000 (by decide)).trans hc.order_eq
  · exact (hi 26001 (by decide)).trans hc.alpha_eq
  · exact (hi 26002 (by decide)).trans hc.beta_eq
  · exact (hi 26003 (by decide)).trans hc.channels_eq
  · exact (hi 26004 (by decide)).trans hc.precision_eq
  · exact (hi 26005 (by decide)).trans hc.weightCount_eq
  · exact (hi 26006 (by decide)).trans hc.outputCount_eq
  · exact (hi 26007 (by decide)).trans hc.shift_eq
  · exact (hi 26008 (by decide)).trans hc.mode_eq
  · exact (hi 26009 (by decide)).trans hc.weights_eq
  · exact (hi 26010 (by decide)).trans hc.left_eq
  · exact (hi 26011 (by decide)).trans hc.right_eq
  · exact (hi 26012 (by decide)).trans hc.output_eq
  · exact (hi 26013 (by decide)).trans hc.buffer_eq
  · exact (hi 26014 (by decide)).trans hc.arena_eq
  · exact (hi 26030 (by decide)).trans hc.zero_eq
  · exact (hi 26031 (by decide)).trans hc.one_eq
  · exact (hi 26032 (by decide)).trans hc.two_eq
  · exact (hi 26042 (by decide)).trans hc.slotWords_eq
  · exact (hi 26045 (by decide)).trans hc.commonBuffer_eq
  · exact (hi 26050 (by decide)).trans hc.leftWords_eq

theorem zero_inputs (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (s : MachineState)
    (hc : RootCached L s) :
    NLABatchedPolynomialWindowData.Inputs
      (NLAFFTClientBatchedCoreRowPadding.panel L.beta 0 L.outputCount 0 0 L.output)
        (run zeroAssignments s) := by
  constructor <;>
    simp [zeroAssignments,run,applyAssignment,destination,value,
      NLAFFTClientBatchedCoreRowPadding.panel,hc.beta_eq,hc.outputCount_eq,hc.output_eq,hc.zero_eq]

theorem restore_inputs (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (s : MachineState)
    (hc : RootCached L s) : NLAFFTClientBatchedCoreTwoProductData.Inputs L (run restoreAssignments s) := by
  constructor <;>
    simp [restoreAssignments,run,applyAssignment,destination,value,
      hc.order_eq,hc.alpha_eq,hc.beta_eq,hc.channels_eq,hc.precision_eq,hc.weightCount_eq,
      hc.outputCount_eq,hc.shift_eq,hc.mode_eq,hc.weights_eq,hc.left_eq,hc.right_eq,
      hc.output_eq,hc.buffer_eq,hc.arena_eq,hc.zero_eq]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 26000 ≤ i) :
    (run zeroAssignments s).indices i=s.indices i ∧
      (run restoreAssignments s).indices i=s.indices i := by
  constructor <;> apply run_index_outside <;> intro a ha
  · have hw : ∀ a∈zeroAssignments,destination a<26000 := by simp [zeroAssignments,destination]
    have hd:=hw a ha
    omega
  · have hw : ∀ a∈restoreAssignments,destination a<26000 := by simp [restoreAssignments,destination]
    have hd:=hw a ha
    omega

end NLAFFTClientBatchedCoreStoppedZeroSetup
