module

/- Attributed source port of PolynomialTallSkinnyClockWork; original pinned source SHA256 1a1e31c202aa5a06785caba53d4242a3014a19c197308aaa84f6150a07d4e97e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyClock
open NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyBody
open NLAFFTClientPolynomialTallSkinnyExecution NLAThinProductBlocking

def linearTileWork (L : Layout) : ℕ := cells L*(L.inputCount+2)+L.order+1

theorem body_clock_bound (K q R : ℕ) (L : Layout) (hKeep : L.keep ≤ 2*L.inputCount+1) :
    bodyClock K q R L+2 ≤
      NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
        2000*linearTileWork L := by
  have hP:=Nat.mul_le_mul_left (400*cells L) hKeep
  dsimp only [bodyClock,linearTileWork]
  nlinarith only [hP,Nat.zero_le (cells L),Nat.zero_le L.order,Nat.zero_le (cells L*L.inputCount)]

theorem output_count_bound (L : Layout) (hw : 0<L.order)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1) :
    8*outputCount L ≤ 32*blockCount L.rows L.order*linearTileWork L := by
  have hCover:=blockCount_cover L.rows L.order hw
  have hCount : outputCount L ≤ blockCount L.rows L.order*(L.order*L.order)*(2*L.inputCount+1) := by
    dsimp only [outputCount,outputStride]
    calc
      L.rows*(L.cols*L.keep) ≤ (blockCount L.rows L.order*L.order)*(L.order*(2*L.inputCount+1)) := by gcongr
      _ = _ := by ring
  have hMult:=Nat.mul_le_mul_left 8 hCount
  dsimp only [linearTileWork,cells]
  nlinarith only [hMult,Nat.zero_le (blockCount L.rows L.order*L.order*L.order),
    Nat.zero_le (blockCount L.rows L.order*(L.order*L.order)*L.inputCount),
    Nat.zero_le (blockCount L.rows L.order*L.order)]

theorem grid_clock_block_bound (K q R : ℕ) (L : Layout) (hw : 0<L.order)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1) :
    gridClock K q R L ≤
      (blockCount L.rows L.order+1)*(blockCount L.inner L.order+1)*
        (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
          4000*linearTileWork L) := by
  let nr:=blockCount L.rows L.order
  let ng:=blockCount L.inner L.order
  let c:=NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount
  let d:=linearTileWork L
  have hd : 1 ≤ d := by dsimp only [d,linearTileWork];omega
  have hb:=body_clock_bound K q R L hKeep
  have hBody : nr*(ng*(bodyClock K q R L+2)+8) ≤ nr*(ng*(c+2000*d)+8) := by gcongr
  have hZero:=output_count_bound L hw hCols hKeep
  have hSetup : 32*nr*d+3*nr+3*ng+nr*8+66 ≤ 100*d*(nr+ng+1) := by
    have hr:=Nat.mul_le_mul_left nr hd
    have hg:=Nat.mul_le_mul_left ng hd
    nlinarith only [hd,hr,hg,Nat.zero_le (nr*d),Nat.zero_le (ng*d)]
  have hTotal : gridClock K q R L ≤ nr*ng*(c+2000*d)+100*d*(nr+ng+1) := by
    dsimp only [gridClock]
    nlinarith only [hBody,hZero,hSetup]
  apply hTotal.trans
  change nr*ng*(c+2000*d)+100*d*(nr+ng+1) ≤ (nr+1)*(ng+1)*(c+4000*d)
  nlinarith only [Nat.zero_le (nr*ng*d),Nat.zero_le (nr*d),Nat.zero_le (ng*d),
    Nat.zero_le (nr*c),Nat.zero_le (ng*c),Nat.zero_le c,Nat.zero_le d]

end NLAFFTClientPolynomialTallSkinnyClock

