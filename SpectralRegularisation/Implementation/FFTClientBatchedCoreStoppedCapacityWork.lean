module

/- Attributed source port of BatchedCoreStoppedCapacityWork; original pinned source SHA256 b8d258e2f24ed1844525a775c1e76ef5563d4a6e8704a4a20af94ef560ff37b0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedDataWork

@[expose] public section

/-! Explicit temporary capacity bounds. The cubic address reservation is
computed by a constant number of Nat operations; no memory gap is cleared.
These bounds concern allocation safety, not a cubic arithmetic running time. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCapacity
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreTwoProductExecution

theorem mul_three_le (x y z C : ℕ) (hx : x≤C) (hy : y≤C) (hz : z≤C) : x*y*z≤C^3 := by
  calc
    x*y*z≤C*C*C := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _=C^3 := by ring

theorem chunks_le_weightCount (L : Layout) (hh : 0<L.halfPrecision) : chunks L≤L.weightCount := by
  by_contra h
  have hc:=NLANaturalTileCover.before_cover L.weightCount L.halfPrecision L.weightCount hh
    (show L.weightCount<NLAFFTClientBatchedCoreTwoProductData.chunks L by omega)
  have hm:=Nat.mul_le_mul_left L.weightCount (show 1≤L.halfPrecision by omega)
  dsimp only [chunks] at *
  nlinarith only [hc,hm]

theorem bufferEnd_le (L : Layout) (C : ℕ) (hc : chunks L≤C) (ha : L.alpha≤C)
    (hg : L.channels≤C) (hb : L.beta≤C) (hh : L.halfPrecision≤C) :
    bufferEnd L≤L.buffer+22*C^3 := by
  have h1:=mul_three_le (chunks L) L.alpha L.halfPrecision C hc ha hh
  have h2:=mul_three_le L.alpha L.channels L.halfPrecision C ha hg hh
  have h3:=mul_three_le L.channels L.beta L.halfPrecision C hg hb hh
  have h4:=mul_three_le (chunks L) L.channels L.halfPrecision C hc hg hh
  have h5:=mul_three_le L.alpha L.beta L.halfPrecision C ha hb hh
  have h6:=mul_three_le (chunks L) L.beta L.halfPrecision C hc hb hh
  dsimp only [bufferEnd,secondBase,firstBase,rightBase,leftBase,weightBase,twicePrecision,triplePrecision]
  nlinarith only [h1,h2,h3,h4,h5,h6]

theorem leafBuffer_le (L : Layout) (C : ℕ) (hC : 1≤C) (ha : L.alpha≤C)
    (hg : L.channels≤C) (hb : L.beta≤C) (hh : L.halfPrecision≤C) :
    leafBuffer L≤L.buffer+16*C^3 := by
  have h1:=mul_three_le L.alpha L.channels L.halfPrecision C ha hg hh
  have h2:=mul_three_le L.beta L.channels L.halfPrecision C hb hg hh
  have h3:=mul_three_le L.channels 1 L.halfPrecision C hg hC hh
  have h4:=mul_three_le 1 1 L.halfPrecision C hC hC hh
  dsimp only [leafBuffer,rightDestination,leftDestination,leftRows,rightRows]
  nlinarith only [h1,h2,h3,h4]

theorem packed_bufferEnd_le (L : Layout) (C : ℕ) (hC : 1≤C) (hc : chunks L≤C)
    (ha : L.alpha≤C) (hg : L.channels≤C) (ho : L.order≤C) (hb : L.beta≤C)
    (hh : L.halfPrecision≤C) :
    bufferEnd (capacityLayout (leafLayout L))≤L.buffer+38*C^3 := by
  have hp:=bufferEnd_le (capacityLayout (leafLayout L)) C hc ha hg ho hh
  have hr:=leafBuffer_le L C hC ha hg hb hh
  change bufferEnd (capacityLayout (leafLayout L))≤leafBuffer L+22*C^3 at hp
  omega

theorem matrix_arena_of_capacity (V : NLAFFTClientPolynomialTallSkinnyData.Layout) (B C : ℕ)
    (hC : 1≤C) (hr : V.rows≤C) (hi : V.inner≤C) (hc : V.cols≤C)
    (hN : V.inputCount≤3*C) (hk : V.keep≤3*C)
    (hl : V.left≤B+38*C^3) (hrr : V.right≤B+38*C^3) (ho : V.output≤B+38*C^3)
    (ha : B+64*C^3≤V.arena) : MatrixArena V := by
  have bound (x y z : ℕ) (hx : x≤C) (hy : y≤C) (hz : z≤3*C) : x*y*z≤3*C^3 := by
    have h:=Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    nlinarith only [h]
  have h1:=bound V.rows V.inner V.inputCount hr hi hN
  have h2:=bound V.inner 1 V.inputCount hi hC hN
  have h3:=bound 1 1 V.inputCount hC hC hN
  have h4:=bound V.inner V.cols V.inputCount hi hc hN
  have h5:=bound V.cols 1 V.inputCount hc hC hN
  have h6:=bound V.rows V.cols V.keep hr hc hk
  have h7:=bound V.cols 1 V.keep hc hC hk
  have h8:=bound 1 1 V.keep hC hC hk
  constructor
  · dsimp only [NLAFFTClientPolynomialTallSkinnyData.leftStride]
    nlinarith only [h1,h2,h3,hl,ha]
  · dsimp only [NLAFFTClientPolynomialTallSkinnyData.rightStride]
    nlinarith only [h4,h5,h3,hrr,ha]
  · nlinarith only [h6,h7,h8,ho,ha]

end NLAFFTClientBatchedCoreStoppedCapacity
