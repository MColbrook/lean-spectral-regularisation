module

/- Attributed logarithmic-rate adaptation of BatchedCoreStoppedLeafRateWork.lean; workspace
source SHA256 5082fb383b79e550a869df38903f81511d640c8e8ed55d317f3aa9603cab870b. The actual
program clocks are retargeted to the checked quotient-FFT clients. Coefficient-degree powers
are replaced by explicit logarithmic factors, with the square-cost premise discharged by the
final fixed-scheme theorem. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRateEnvelopeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLeafClockWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLeafRate
open NLAThinProductBlocking NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData
open NLAFFTClientBatchedCoreStoppedGridClock NLAFFTClientBatchedCoreStoppedRateEnvelope NLAFFTClientBatchedCoreStoppedFixedSquareMass

/- Internal arithmetic transport. The closed stage theorem supplies hSquare
from the fixed checked matrix scheme before any runtime data. -/
theorem finish_from_square (q R : ℕ) (omega C : ℝ) (hC : 0<C)
    (hSquare : ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
      (squareBudget 32 q R g H:ℝ) ≤ C*logFactor n*
        ((g:ℝ)*(n:ℝ)*((1:ℝ)+(G:ℝ)^(omega-2))))
    (L : Layout) (g H shift vs ws : ℕ) (hg : 0<g) (hH : 0<H)
    (hm : g*H=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision)
    (hStop : ¬2*g<L.alpha) (hCap : g ≤ channelCap L) :
    ((NLAFFTClientBatchedCorePackedLeafData.closedClock 32 q R
      (currentLayout L g H shift vs ws)+19:ℕ):ℝ) ≤
        (15*C+10000)*envelope L omega := by
  have hn : 0<L.halfPrecision := by rw [←hm];positivity
  have hF : 0 ≤ logFactor L.halfPrecision := by dsimp only [logFactor];positivity
  have hZ : 0 ≤ powerFactor L omega := by dsimp only [powerFactor];positivity
  have hS:=hSquare g H L.halfPrecision (channelCap L) hg hH hm.le hCap
  have hCover:=(block_weights L g hg hCap).2
  have hWeighted:=weighted_bound (blockCount L.beta g) g L.halfPrecision (width L) 1
    C (logFactor L.halfPrecision) (powerFactor L omega) (squareBudget 32 q R g H)
      hC.le hF hZ (by simpa only [one_mul] using hCover) hS
  have hProduct : (blockCount L.beta g:ℝ)*(squareBudget 32 q R g H:ℝ) ≤
      C*envelope L omega := by
    convert hWeighted using 1 <;> dsimp only [envelope] <;> ring
  have hRaw:=NLAFFTClientBatchedCoreStoppedLeafClock.finish_clock_bound 32 q R L g H shift vs ws
    hg hH hm hw hStop
  have hRaw' : ((NLAFFTClientBatchedCorePackedLeafData.closedClock 32 q R
      (currentLayout L g H shift vs ws)+19:ℕ):ℝ) ≤
        13*(blockCount L.beta g:ℝ)*(squareBudget 32 q R g H:ℝ)+
          ((28*(g*H)*(L.alpha+L.beta)+157:ℕ):ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hRaw
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_assoc] using hc
  have ha : L.alpha+L.beta ≤ width L := by
    exact Nat.add_le_add_right (Nat.le_max_right 1 L.alpha) L.beta
  have hO : 28*(g*H)*(L.alpha+L.beta)+157 ≤ 28*L.halfPrecision*width L+157 := by
    rw [hm]
    gcongr
  have hO' : ((28*(g*H)*(L.alpha+L.beta)+157:ℕ):ℝ) ≤
      28*(L.halfPrecision:ℝ)*(width L:ℝ)+157 := by exact_mod_cast hO
  obtain ⟨hNW,h1⟩:=envelope_ge L omega hn
  have hE : 0 ≤ envelope L omega := le_trans (by norm_num) h1
  have hCE : 0 ≤ C*envelope L omega := mul_nonneg hC.le hE
  nlinarith only [hRaw',hProduct,hO',hNW,h1,hCE]

end NLAFFTClientBatchedCoreStoppedLeafRate
