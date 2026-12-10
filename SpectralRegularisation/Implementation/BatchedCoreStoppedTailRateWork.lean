module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedStepRateWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedLeafRateWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedRootWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedTailRate
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedData NLABatchedCoreStoppedSchedule
open NLABatchedCoreStoppedLoop NLABatchedCoreStoppedRateEnvelope NLABatchedCoreStoppedFixedSquareMass
open NLABatchedCoreStoppedStepRate NLABatchedCoreStoppedLeafRate

/- The supplied square inequality is a static intermediate lemma. The final
uniform existence theorem discharges it from the fixed rational scheme. -/
theorem tailClock_bound (q R : ℕ) (omega C : ℝ) (hC : 0<C)
    (hSquare : ∀ (g H n G : ℕ),0<g → 0<H → g*H ≤ n → g ≤ G →
      (NLABatchedCoreStoppedGridClock.squareBudget (2^16) q R g H:ℝ) ≤ C*logFactor n*
        ((g:ℝ)*(n:ℝ)*((n:ℝ)^(1/16:ℝ)+(G:ℝ)^(omega-2))))
    (L : Layout) (ha : L.alpha ≤ L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision)
    (depth : ℕ) : ∀ (level g shift vs ws : ℕ),0<g →
      g*2^depth=L.halfPrecision → g ≤ channelCap L →
        (tailClock (2^16) q R L depth level g shift vs ws:ℝ) ≤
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
      have heq : tailClock (2^16) q R L (d+1) level g shift vs ws=
          stepClock q R L g (2^d) shift vs ws+
            tailClock (2^16) q R L d (level+1) (2*g) (shift+2^d)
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

end NLABatchedCoreStoppedTailRate
