module

/- Attributed logarithmic-rate adaptation of BatchedCoreStoppedStepRateWork.lean; workspace
source SHA256 4dfcfb7b6d3b16211f77d3889d72aae04be79593251dac9499803f17bfa1d6a4. The actual
program clocks are retargeted to the checked quotient-FFT clients. Coefficient-degree powers
are replaced by explicit logarithmic factors, with the square-cost premise discharged by the
final fixed-scheme theorem. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRateEnvelopeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedStepClockWork

@[expose] public section

/-! Internal arithmetic transport of the already derived square bound. The
closed uniform theorem supplies that bound from the checked fixed Scheme;
it is not a runtime input to the program. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedStepRate
open NLAThinProductBlocking NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData
open NLAFFTClientBatchedCoreStoppedGridClock NLAFFTClientBatchedCoreStoppedRateEnvelope NLAFFTClientBatchedCoreStoppedFixedSquareMass

def stepClock (q R : ℕ) (L : Layout) (g h shift vs ws : ℕ) : ℕ :=
  NLAFFTClientBatchedCoreSharedLowerExecution.sharedClock 32 q R (lowerLayout L g h shift vs ws)+
    NLAFFTClientBatchedCoreStoppedCrossCall.crossClock L g h+3*h+28

theorem step_from_square (q R : ℕ) (omega C : ℝ) (hC : 0<C)
    (hSquare : ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
      (squareBudget 32 q R g H:ℝ) ≤ C*logFactor n*
        ((g:ℝ)*(n:ℝ)*((1:ℝ)+(G:ℝ)^(omega-2))))
    (L : Layout) (g h shift vs ws : ℕ) (hg : 0<g) (hh : 0<h)
    (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision)
    (hRun : 2*g<L.alpha) (hCap : g ≤ channelCap L) :
    (stepClock q R L g h shift vs ws:ℝ) ≤ (15*C+10000)*envelope L omega := by
  have hn : 0<L.halfPrecision := by rw [←hm];positivity
  have hmHalf : g*h ≤ L.halfPrecision := by nlinarith only [hm,Nat.zero_le (g*h)]
  have hF : 0 ≤ logFactor L.halfPrecision := by dsimp only [logFactor];positivity
  have hZ : 0 ≤ powerFactor L omega := by dsimp only [powerFactor];positivity
  have hFirstSquare:=hSquare g h L.halfPrecision (channelCap L) hg hh hmHalf hCap
  have hSecondSquare:=hSquare g (2*h) L.halfPrecision (channelCap L) hg (by omega) hm.le hCap
  obtain ⟨hACover,hBCover⟩:=block_weights L g hg hCap
  have hFirstWeighted:=weighted_bound (blockCount L.alpha g+1) g L.halfPrecision (width L) 3
    C (logFactor L.halfPrecision) (powerFactor L omega) (squareBudget 32 q R g h)
      hC.le hF hZ hACover hFirstSquare
  have hSecondWeighted:=weighted_bound (blockCount L.beta g) g L.halfPrecision (width L) 1
    C (logFactor L.halfPrecision) (powerFactor L omega) (squareBudget 32 q R g (2*h))
      hC.le hF hZ (by simpa only [one_mul] using hBCover) hSecondSquare
  have hFirst : (blockCount L.alpha g+1:ℕ)* (squareBudget 32 q R g h:ℝ) ≤
      3*C*envelope L omega := by
    convert hFirstWeighted using 1 <;> dsimp only [envelope] <;> ring
  have hSecond : (blockCount L.beta g:ℝ)*(squareBudget 32 q R g (2*h):ℝ) ≤
      C*envelope L omega := by
    convert hSecondWeighted using 1 <;> dsimp only [envelope] <;> ring
  have hNat:=NLAFFTClientBatchedCoreStoppedStepClock.iteration_clock_bound 32 q R L g h shift vs ws
    hg hh hm hw hRun
  have hAssoc : stepClock q R L g h shift vs ws ≤
      3*(blockCount L.alpha g+1)*squareBudget 32 q R g h+
        6*blockCount L.beta g*squareBudget 32 q R g (2*h)+
          (4000*g*h*(L.alpha+L.beta+1)+1000) := by
    change NLAFFTClientBatchedCoreSharedLowerExecution.sharedClock 32 q R (lowerLayout L g h shift vs ws)+
      NLAFFTClientBatchedCoreStoppedCrossCall.crossClock L g h+3*h+28 ≤ _
    nlinarith only [hNat]
  have hRaw : (stepClock q R L g h shift vs ws:ℝ) ≤
      3*(blockCount L.alpha g+1:ℕ)*(squareBudget 32 q R g h:ℝ)+
        6*(blockCount L.beta g:ℝ)*(squareBudget 32 q R g (2*h):ℝ)+
          ((4000*g*h*(L.alpha+L.beta+1)+1000:ℕ):ℝ) := by exact_mod_cast hAssoc
  have hOver:=overhead_bound L omega g h hn hmHalf
  have hE : 0 ≤ envelope L omega := le_trans (by norm_num) (envelope_ge L omega hn).2
  nlinarith only [hRaw,hOver,hFirst,hSecond,hE]

end NLAFFTClientBatchedCoreStoppedStepRate
