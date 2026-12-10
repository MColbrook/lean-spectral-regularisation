module

/- Attributed source port of BatchedCoreArbitraryOrderSetupWork; original pinned source SHA256 3e602a058f7049f6e4c5e494930e3f07b7e3bc58c5e39ff102af09df182bd19d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderDataWork
public import SpectralRegularisation.Implementation.BatchedCoreDyadicOrderWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryOrderSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreArbitraryOrderData

structure RawCached (L : Layout) (s : MachineState) : Prop where
  order : s.indices 27400=L.order
  alpha : s.indices 27401=L.alpha
  beta : s.indices 27402=L.beta
  channels : s.indices 27403=L.channels
  precision : s.indices 27404=L.halfPrecision
  weightCount : s.indices 27405=L.weightCount
  outputCount : s.indices 27406=L.outputCount
  shift : s.indices 27407=L.shift
  mode : s.indices 27408=L.mode
  weights : s.indices 27409=L.weights
  left : s.indices 27410=L.left
  right : s.indices 27411=L.right
  output : s.indices 27412=L.output
  buffer : s.indices 27413=L.buffer
  arena : s.indices 27414=L.arena
  zero : s.indices 27900=0

structure PaddedCached (L : Layout) (N depth : ℕ) (s : MachineState) : Prop where
  raw : RawCached L s
  precision : s.indices 27500=N
  depth : s.indices 27501=depth
  gap : s.indices 27502=NLAFFTClientBatchedCoreArbitraryOrderData.gap L N
  left : s.indices 27503=NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L
  right : s.indices 27504=NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N
  sourceEnd : s.indices 27505=NLAFFTClientBatchedCoreArbitraryOrderData.sourceEnd L N
  outputCount : s.indices 27506=L.outputCount+NLAFFTClientBatchedCoreArbitraryOrderData.gap L N

def rawAssignments : List Assignment := [
  .literal 27900 0,.add 27400 0 27900,.add 27401 1 27900,.add 27402 2 27900,
  .add 27403 3 27900,.add 27404 4 27900,.add 27405 5 27900,.add 27406 6 27900,
  .add 27407 7 27900,.add 27408 8 27900,.add 27409 15 27900,.add 27410 16 27900,
  .add 27411 17 27900,.add 27412 18 27900,.add 27413 19 27900,.add 27414 20 27900]

def addressAssignments : List Assignment := [
  .add 27500 103 27900,.add 27501 100 27900,.sub 27502 27500 27404,
  .literal 27901 2,.mul 27902 27404 27901,.add 27503 27413 27902,
  .mul 27903 27401 27500,.mul 27903 27903 27901,.add 27504 27503 27903,
  .mul 27904 27402 27500,.mul 27904 27904 27901,.add 27505 27504 27904,
  .add 27506 27406 27502]

def leftAssignments : List Assignment := [
  .add 0 27401 27900,.add 1 27401 27900,.literal 2 1,.add 3 27404 27900,
  .add 4 27500 27900,.literal 5 0,.literal 6 0,.add 7 27404 27900,.literal 8 0,
  .mul 9 27401 27404,.literal 10 1,.add 11 27502 27900,
  .add 15 27410 27900,.add 16 27503 27900]

def rightAssignments : List Assignment := [
  .add 0 27402 27900,.add 1 27402 27900,.literal 2 1,.add 3 27404 27900,
  .add 4 27500 27900,.literal 5 0,.literal 6 0,.add 7 27404 27900,.literal 8 0,
  .mul 9 27402 27404,.literal 10 1,.literal 11 0,
  .add 15 27411 27900,.add 16 27504 27900]

def coreAssignments : List Assignment := [
  .literal 0 1,.add 1 27401 27900,.add 2 27402 27900,.literal 3 1,
  .add 4 27500 27900,.add 5 27405 27900,.add 6 27506 27900,.literal 7 0,.literal 8 1,
  .add 15 27409 27900,.add 16 27503 27900,.add 17 27504 27900,.literal 18 0,
  .add 19 27505 27900,.literal 20 0]

theorem raw_transfer (L : Layout) (s t : MachineState) (hc : RawCached L s)
    (hi : ∀ i,27400 ≤ i → t.indices i=s.indices i) : RawCached L t := by
  constructor
  · exact (hi 27400 (by decide)).trans hc.order
  · exact (hi 27401 (by decide)).trans hc.alpha
  · exact (hi 27402 (by decide)).trans hc.beta
  · exact (hi 27403 (by decide)).trans hc.channels
  · exact (hi 27404 (by decide)).trans hc.precision
  · exact (hi 27405 (by decide)).trans hc.weightCount
  · exact (hi 27406 (by decide)).trans hc.outputCount
  · exact (hi 27407 (by decide)).trans hc.shift
  · exact (hi 27408 (by decide)).trans hc.mode
  · exact (hi 27409 (by decide)).trans hc.weights
  · exact (hi 27410 (by decide)).trans hc.left
  · exact (hi 27411 (by decide)).trans hc.right
  · exact (hi 27412 (by decide)).trans hc.output
  · exact (hi 27413 (by decide)).trans hc.buffer
  · exact (hi 27414 (by decide)).trans hc.arena
  · exact (hi 27900 (by decide)).trans hc.zero

theorem padded_transfer (L : Layout) (N depth : ℕ) (s t : MachineState)
    (hc : PaddedCached L N depth s) (hi : ∀ i,27400 ≤ i → t.indices i=s.indices i) :
    PaddedCached L N depth t := by
  refine ⟨raw_transfer L s t hc.raw hi,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi 27500 (by decide)).trans hc.precision
  · exact (hi 27501 (by decide)).trans hc.depth
  · exact (hi 27502 (by decide)).trans hc.gap
  · exact (hi 27503 (by decide)).trans hc.left
  · exact (hi 27504 (by decide)).trans hc.right
  · exact (hi 27505 (by decide)).trans hc.sourceEnd
  · exact (hi 27506 (by decide)).trans hc.outputCount

theorem raw_values (L : Layout) (s : MachineState) (hi : Inputs L s) :
    RawCached L (run rawAssignments s) := by
  constructor <;> simp [rawAssignments,run,applyAssignment,destination,value,
    hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
    hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
    hi.output_eq,hi.buffer_eq,hi.arena_eq]

theorem address_values (L : Layout) (N depth : ℕ) (s : MachineState)
    (hc : RawCached L s) (hN : s.indices 103=N) (hd : s.indices 100=depth) :
    PaddedCached L N depth (run addressAssignments s) := by
  constructor
  · constructor <;> simp [addressAssignments,run,applyAssignment,destination,value,
      hc.order,hc.alpha,hc.beta,hc.channels,hc.precision,hc.weightCount,hc.outputCount,
      hc.shift,hc.mode,hc.weights,hc.left,hc.right,hc.output,hc.buffer,hc.arena,hc.zero]
  all_goals simp [addressAssignments,run,applyAssignment,destination,value,
    hc.precision,hc.alpha,hc.beta,hc.outputCount,hc.buffer,hc.zero,hN,hd,
    gap,NLAFFTClientBatchedCoreArbitraryOrderData.leftBase,NLAFFTClientBatchedCoreArbitraryOrderData.rightBase,sourceEnd]
  all_goals ring

theorem left_values (L : Layout) (N depth : ℕ) (s : MachineState) (hc : PaddedCached L N depth s) :
    NLABatchedPolynomialWindowData.Inputs
      (NLAFFTClientBatchedCoreRowPadding.panel L.alpha L.halfPrecision N (gap L N) L.left (NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L))
        (run leftAssignments s) := by
  constructor <;> simp [leftAssignments,run,applyAssignment,destination,value,
    NLAFFTClientBatchedCoreRowPadding.panel,hc.raw.alpha,hc.raw.precision,hc.raw.left,hc.raw.zero,
    hc.precision,hc.gap,hc.left]

theorem right_values (L : Layout) (N depth : ℕ) (s : MachineState) (hc : PaddedCached L N depth s) :
    NLABatchedPolynomialWindowData.Inputs
      (NLAFFTClientBatchedCoreRowPadding.panel L.beta L.halfPrecision N 0 L.right (NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N))
        (run rightAssignments s) := by
  constructor <;> simp [rightAssignments,run,applyAssignment,destination,value,
    NLAFFTClientBatchedCoreRowPadding.panel,hc.raw.beta,hc.raw.precision,hc.raw.right,hc.raw.zero,
    hc.precision,hc.right]

theorem core_values (L : Layout) (N depth : ℕ) (s : MachineState) (hc : PaddedCached L N depth s) :
    Inputs (padded L N) (run coreAssignments s) := by
  constructor <;> simp [coreAssignments,run,applyAssignment,destination,value,padded,
    hc.raw.alpha,hc.raw.beta,hc.raw.weightCount,hc.raw.weights,hc.raw.zero,
    hc.precision,hc.left,hc.right,hc.sourceEnd,hc.outputCount]

end NLAFFTClientBatchedCoreArbitraryOrderSetup
