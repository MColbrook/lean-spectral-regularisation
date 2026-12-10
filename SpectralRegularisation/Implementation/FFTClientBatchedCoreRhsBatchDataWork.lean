module

/- Attributed source port of BatchedCoreRhsBatchDataWork; original pinned source SHA256 2da7fb3134ad66d53738ce63295fa753913b73aed434c0f256278f514b6a5a44. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelCallerWork

@[expose] public section

/-! An RHS column batch reuses the already stored common first product.
The temporary lies in reserved buffer space after the actual C1 interval;
no instruction clears an address gap. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchData
open NLAFFTClientBatchedCoreTwoProductData

def batchCount (L : Layout) (start : ℕ) : ℕ := min L.channels (L.beta-start)

def firstEnd (L : Layout) : ℕ := firstBase L+4*(chunks L*L.channels)*L.halfPrecision

def tileBase (L : Layout) : ℕ :=
  firstBase L+4*(chunks L*L.channels+L.beta+1)*L.halfPrecision

def tileEnd (L : Layout) (count : ℕ) : ℕ :=
  tileBase L+4*(L.channels*count)*L.halfPrecision

def gatherLayout (L : Layout) (start count : ℕ) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.channels,sourceRows:=L.channels,sourceCols:=L.beta,
    sourceCount:=twicePrecision L,outCount:=twicePrecision L,rowStart:=0,colStart:=start,
    rowStride:=L.beta*twicePrecision L,colStride:=twicePrecision L,
    rowCap:=L.channels*(L.beta*twicePrecision L),outCols:=count,
    shift:=0,source:=rightBase L,output:=tileBase L}

def productLayout (L : Layout) (count : ℕ) : NLAFFTClientPolynomialTallSkinnyData.Layout :=
  {order:=L.order,rows:=chunks L,inner:=L.channels,cols:=count,
    inputCount:=twicePrecision L,keep:=triplePrecision L,left:=firstBase L,
    right:=tileBase L,output:=secondBase L,arena:=L.arena}

def joinLayout (L : Layout) (start count : ℕ) : NLABatchedPolynomialJoinData.Layout :=
  {rows:=chunks L,cols:=count,inputCount:=triplePrecision L,outputCount:=L.outputCount,
    step:=L.halfPrecision,shift:=L.shift,source:=secondBase L,
    output:=L.output+2*(start*L.outputCount)}

theorem count_bounds (L : Layout) (start : ℕ) :
    batchCount L start ≤ L.channels ∧ batchCount L start ≤ L.beta-start :=
  ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

theorem count_positive (L : Layout) (start : ℕ) (hg : 0<L.channels) (hs : start<L.beta) :
    0<batchCount L start := by
  exact lt_min hg (Nat.sub_pos_of_lt hs)

theorem count_cropped (L : Layout) (start : ℕ) (hs : start ≤ L.beta) :
    start+batchCount L start ≤ L.beta := by
  have h:=(count_bounds L start).2
  omega

theorem reserved_room (L : Layout) (count : ℕ) (hg : 0<L.channels) (hr : 0<L.beta)
    (ha : 2*L.channels+1 ≤ L.alpha) (hb : count ≤ L.beta) :
    L.beta+1+L.channels*count ≤ L.alpha*L.beta := by
  have hp : 0<L.channels*L.beta := Nat.mul_pos hg hr
  have hm:=Nat.mul_le_mul_left L.channels hb
  have hm':=Nat.mul_le_mul_right L.beta ha
  nlinarith only [hp,hm,hm']

theorem first_before_tile (L : Layout) : firstEnd L ≤ tileBase L := by
  dsimp only [firstEnd,tileBase]
  nlinarith only [Nat.zero_le ((L.beta+1)*L.halfPrecision)]

theorem tile_before_second (L : Layout) (count : ℕ) (hg : 0<L.channels) (hr : 0<L.beta)
    (ha : 2*L.channels+1 ≤ L.alpha) (hb : count ≤ L.beta) :
    tileEnd L count ≤ secondBase L := by
  have h:=Nat.mul_le_mul_right (4*L.halfPrecision) (reserved_room L count hg hr ha hb)
  dsimp only [tileEnd,tileBase,secondBase,twicePrecision]
  nlinarith only [h]

theorem gather_before (L : Layout) (start count : ℕ) :
    (gatherLayout L start count).source+
      2*((gatherLayout L start count).sourceRows*(gatherLayout L start count).rowStride+
        (gatherLayout L start count).sourceCols*(gatherLayout L start count).colStride+
        (gatherLayout L start count).sourceCount) ≤ (gatherLayout L start count).output := by
  dsimp only [gatherLayout,tileBase,firstBase,twicePrecision]
  nlinarith only [Nat.zero_le (chunks L*L.channels*L.halfPrecision)]

theorem gather_end (L : Layout) (start count : ℕ) :
    (gatherLayout L start count).output+
      2*(gatherLayout L start count).outCount*
        ((gatherLayout L start count).outRows*(gatherLayout L start count).outCols)=tileEnd L count := by
  dsimp only [gatherLayout,tileEnd,twicePrecision]
  ring

theorem product_sources_before (L : Layout) (count : ℕ) (hg : 0<L.channels) (hr : 0<L.beta)
    (ha : 2*L.channels+1 ≤ L.alpha) (hb : count ≤ L.beta) :
    (productLayout L count).left+
        2*((productLayout L count).rows*(productLayout L count).inner*(productLayout L count).inputCount)
      ≤ (productLayout L count).output ∧
    (productLayout L count).right+
        2*((productLayout L count).inner*(productLayout L count).cols*(productLayout L count).inputCount)
      ≤ (productLayout L count).output := by
  have htile:=tile_before_second L count hg hr ha hb
  have hfirst:=first_before_tile L
  have htile0 : tileBase L ≤ tileEnd L count := by simp only [tileEnd];omega
  constructor
  · have h:=hfirst.trans (htile0.trans htile)
    dsimp only [productLayout,twicePrecision]
    dsimp only [firstEnd] at h
    nlinarith only [h]
  · dsimp only [productLayout,twicePrecision]
    dsimp only [tileEnd] at htile
    nlinarith only [htile]

theorem product_end (L : Layout) (count : ℕ) (hb : count ≤ L.beta) :
    NLAFFTClientPolynomialTallSkinnyData.outputEnd (productLayout L count) ≤ bufferEnd L := by
  have h:=Nat.mul_le_mul_left (6*chunks L*L.halfPrecision) hb
  dsimp only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
    NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,
    productLayout,bufferEnd,triplePrecision]
  nlinarith only [h]

theorem join_before (L : Layout) (start count : ℕ) (hb : count ≤ L.beta)
    (hOutput : bufferEnd L ≤ L.output) :
    (joinLayout L start count).source+NLABatchedPolynomialJoinData.inputWords (joinLayout L start count)
      ≤ (joinLayout L start count).output := by
  have h:=product_end L count hb
  dsimp only [joinLayout,NLABatchedPolynomialJoinData.inputWords,
    NLABatchedPolynomialJoinData.inputCoefficients,NLABatchedPolynomialJoinData.inputCells]
  dsimp only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
    NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,productLayout] at h
  nlinarith only [h,hOutput,Nat.zero_le (start*L.outputCount)]

theorem join_output_cropped (L : Layout) (start count : ℕ) (hs : start+count ≤ L.beta) :
    NLABatchedPolynomialJoinData.outputEnd (joinLayout L start count) ≤
      L.output+2*(L.beta*L.outputCount) := by
  have h:=Nat.mul_le_mul_right (2*L.outputCount) hs
  dsimp only [NLABatchedPolynomialJoinData.outputEnd,NLABatchedPolynomialJoinData.outputWords,
    NLABatchedPolynomialJoinData.outputCoefficients,joinLayout] at *
  nlinarith only [h]

end NLAFFTClientBatchedCoreRhsBatchData
