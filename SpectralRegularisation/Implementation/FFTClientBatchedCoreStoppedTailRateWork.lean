module

/- Attributed logarithmic-rate adaptation of BatchedCoreStoppedTailRateWork.lean; workspace
source SHA256 c9ecb4176f74512d0c624e64f6c209d94e3ead00766606756b8baf9273c87e39. The actual
program clocks are retargeted to the checked quotient-FFT clients. Coefficient-degree powers
are replaced by explicit logarithmic factors, with the square-cost premise discharged by the
final fixed-scheme theorem. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedStepRateWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLeafRateWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedTailRate
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedSchedule
open NLAFFTClientBatchedCoreStoppedLoop NLAFFTClientBatchedCoreStoppedRateEnvelope NLAFFTClientBatchedCoreStoppedFixedSquareMass
open NLAFFTClientBatchedCoreStoppedStepRate NLAFFTClientBatchedCoreStoppedLeafRate

/- The supplied square inequality is a static intermediate lemma. The final
uniform existence theorem discharges it from the fixed rational scheme. -/
theorem tailClock_bound (q R : ℕ) (omega C : ℝ) (hC : 0<C)
    (hSquare : ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
      (NLAFFTClientBatchedCoreStoppedGridClock.squareBudget 32 q R g H:ℝ) ≤ C*logFactor n*
        ((g:ℝ)*(n:ℝ)*((1:ℝ)+(G:ℝ)^(omega-2))))
    (L : Layout) (ha : L.alpha ≤ L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision)
    (depth : ℕ) : ∀ (level g shift vs ws : ℕ),0<g →
      g*2^depth=L.halfPrecision → g ≤ channelCap L →
        (tailClock 32 q R L depth level g shift vs ws:ℝ) ≤
          (depth+1:ℕ)*(15*C+10000)*envelope L omega := by
  induction depth with
  | zero =>
    intro level g shift vs ws hg hm hCap
    have hStop:=terminal_stops L.alpha g L.halfPrecision ha hm
    have hm' : g*1=L.halfPrecision := by simpa only [pow_zero] using hm
    have h:=finish_from_square q R omega C hC hSquare L g 1 shift vs ws hg
      (by decide) hm' hw hStop hCap
    simpa only [tailClock,Nat.zero_add,Nat.cast_one,one_mul] using h
  | succ d ih =>
    intro level g shift vs ws hg hm hCap
    have hh:=positive_dyadic d
    by_cases hRun : 2*g<L.alpha
    · have hm' : g*(2*2^d)=L.halfPrecision := by simpa only [dyadic_half] using hm
      have hStep:=step_from_square q R omega C hC hSquare L g (2^d) shift vs ws
        hg hh hm' hw hRun hCap
      have hmNext:=dyadic_mass_next g d L.halfPrecision hm
      have hCapNext : 2*g ≤ channelCap L :=
        (Nat.le_of_lt hRun).trans (Nat.le_max_right 1 L.alpha)
      have hChild:=ih (level+1) (2*g) (shift+2^d)
        (slotLeft L (level+1)) (slotRight L (level+1)) (by omega) hmNext hCapNext
      have heq : tailClock 32 q R L (d+1) level g shift vs ws=
          stepClock q R L g (2^d) shift vs ws+
            tailClock 32 q R L d (level+1) (2*g) (shift+2^d)
              (slotLeft L (level+1)) (slotRight L (level+1)) := by
        simp only [tailClock,if_pos hRun,stepClock]
      rw [heq,Nat.cast_add]
      simp only [Nat.cast_add,Nat.cast_one] at hChild ⊢
      nlinarith only [hStep,hChild]
    · have h:=finish_from_square q R omega C hC hSquare L g (2^(d+1)) shift vs ws hg
        (positive_dyadic (d+1)) hm hw hRun hCap
      have hn : 0<L.halfPrecision := by rw [←hm];positivity
      have hE : 0 ≤ envelope L omega := le_trans (by norm_num) (envelope_ge L omega hn).2
      have hD : 0 ≤ (15*C+10000)*envelope L omega := mul_nonneg (by linarith) hE
      have hMul : 0 ≤ (d:ℝ)*((15*C+10000)*envelope L omega) :=
        mul_nonneg (Nat.cast_nonneg d) hD
      rw [tailClock,if_neg hRun]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h ⊢
      nlinarith only [h,hD,hMul]

end NLAFFTClientBatchedCoreStoppedTailRate
