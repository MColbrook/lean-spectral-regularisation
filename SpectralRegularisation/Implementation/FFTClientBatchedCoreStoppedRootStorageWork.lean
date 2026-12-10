module

/- Attributed source port of BatchedCoreStoppedRootStorageWork; original pinned source SHA256 7fb63e00d8a51aa540150ae05a3909aeaa9c6f0cd7f532a6e95b84c35822e042. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCapacityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCapacity
open NLABatchedCoreTwoProductWindowReference

def dimensionCap (L : Layout) : ℕ :=
  1+L.alpha+L.beta+L.halfPrecision+L.weightCount+L.outputCount

/- Only ordinary dimension and source/address inequalities. There is no
per-level Valid, prepared intermediate, trace, clock or allocator witness. -/
structure RootStorage (L : Layout) : Prop where
  initial_channel : L.channels=1
  precision_pos : 0<L.halfPrecision
  cutoff_fits : L.alpha≤L.halfPrecision
  weight_guard : L.weights+2*(L.weightCount+L.alpha*L.weightCount+2*L.halfPrecision)≤L.buffer
  left_guard : L.left+2*(L.alpha*L.halfPrecision+2*L.halfPrecision)≤L.buffer
  right_guard : L.right+2*(L.beta*L.halfPrecision+2*L.halfPrecision)≤L.buffer
  temporary_before_output : commonBuffer L+64*(dimensionCap L)^3≤L.output
  accumulator_before_arena : L.output+2*(L.beta*L.outputCount)≤L.arena

theorem dimension_bounds (L : Layout) :
    1≤dimensionCap L ∧ L.alpha≤dimensionCap L ∧ L.beta≤dimensionCap L ∧
      L.halfPrecision≤dimensionCap L ∧ L.weightCount≤dimensionCap L ∧ L.outputCount≤dimensionCap L := by
  dsimp only [dimensionCap]
  omega

theorem buffer_before_common (L : Layout) : L.buffer≤commonBuffer L := by
  dsimp only [commonBuffer,slotLeft]
  omega

theorem mass_bounds (L : Layout) (g N : ℕ) (hg : 0<g) (hN : 0<N)
    (hm : g*N=L.halfPrecision) : g≤L.halfPrecision ∧ N≤L.halfPrecision := by
  have h1:=Nat.mul_le_mul_left g (show 1≤N by omega)
  have h2:=Nat.mul_le_mul_right N (show 1≤g by omega)
  constructor <;> nlinarith only [h1,h2,hm]

theorem original_sources_before (L : Layout) (v : RootStorage L) :
    L.weights+2*(L.alpha*L.weightCount)≤L.buffer ∧
      L.left+2*(L.alpha*L.halfPrecision)≤L.buffer ∧
      L.right+2*(L.beta*L.halfPrecision)≤L.buffer := by
  constructor
  · nlinarith only [v.weight_guard,Nat.zero_le L.weightCount,Nat.zero_le L.halfPrecision]
  constructor
  · nlinarith only [v.left_guard,Nat.zero_le L.halfPrecision]
  · nlinarith only [v.right_guard,Nat.zero_le L.halfPrecision]

theorem weight_read_before (L : Layout) (v : RootStorage L) (g h shift vs ws : ℕ)
    (hh : 0<h) (hN : h≤L.halfPrecision) :
    sourceReadEnd (weightLayout (lowerLayout L g h shift vs ws))≤L.buffer := by
  have hc:=NLAThinProductBlocking.blockCount_width_lt L.weightCount h hh
  change L.weights+2*(NLAThinProductBlocking.blockCount L.weightCount h*h+L.alpha*L.weightCount+h)≤L.buffer
  nlinarith only [hc,hN,v.weight_guard]

theorem initial_left_read_before (L : Layout) (v : RootStorage L) (g h shift : ℕ)
    (hg : 0<g) (hm : g*(2*h)=L.halfPrecision) :
    sourceReadEnd (leftLayout (lowerLayout L g h shift L.left L.right))≤L.buffer := by
  have hN:=Nat.mul_le_mul_right (2*h) (show 1≤g by omega)
  change L.left+2*(L.alpha*(g*(2*h))+g*(2*h)+h)≤L.buffer
  nlinarith only [hm,hN,v.left_guard]

theorem initial_right_read_before (L : Layout) (v : RootStorage L) (g h shift : ℕ)
    (hg : 0<g) (hm : g*(2*h)=L.halfPrecision) :
    sourceReadEnd (rightLayout (lowerLayout L g h shift L.left L.right))≤L.buffer := by
  have hN:=Nat.mul_le_mul_right (2*h) (show 1≤g by omega)
  change L.right+2*(g*(2*h)+L.beta*(g*(2*h))+h)≤L.buffer
  nlinarith only [hm,hN,v.right_guard]

end NLAFFTClientBatchedCoreStoppedRootStorage
