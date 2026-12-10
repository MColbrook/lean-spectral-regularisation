module

/- Attributed logarithmic-rate adaptation of BatchedCoreStoppedCappedRateWork.lean;
workspace source SHA256 47fbc44c6a1522a0f2be23730e137da4469c424e37c662e99fabd4ad63426975.
The actual program clocks are retargeted to the checked quotient-FFT clients.
Coefficient-degree powers are replaced by explicit logarithmic factors, with the square-cost
premise discharged by the final fixed-scheme theorem. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedClosedRateWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCappedRate
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedRateEnvelope
open NLAFFTClientBatchedCoreStoppedClosedRate NLAFFTClientBatchedCoreStoppedRoot

def targetEnvelope (L : Layout) : ℝ := closedEnvelope L (119/50:ℝ)

theorem exponent_cap (L : Layout) (omega : ℝ) (hu : omega ≤ (119/50:ℝ)) :
    closedEnvelope L omega ≤ targetEnvelope L := by
  have hG : (1:ℝ) ≤ channelCap L := by exact_mod_cast Nat.le_max_left 1 L.alpha
  have hPower:=Real.rpow_le_rpow_of_exponent_le hG (sub_le_sub_right hu 2)
  dsimp only [closedEnvelope,targetEnvelope,powerFactor]
  gcongr

theorem exists_fixed_target_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,
      2 ≤ q ∧ 0<C ∧
        ∀ (L : Layout) (depth : ℕ),L.halfPrecision=2^depth →
          L.alpha ≤ L.halfPrecision → L.weightCount ≤ L.halfPrecision →
            (rootClock 32 q R L depth:ℝ) ≤ C*targetEnvelope L := by
  obtain ⟨q,R,scheme,hq,_hRank,omega,C,_ho,hu,hC,hClock⟩:=exists_fixed_root_clock
  refine ⟨q,R,scheme,C,hq,hC,?_⟩
  intro L depth hDepth ha hw
  exact (hClock L depth hDepth ha hw).trans
    (mul_le_mul_of_nonneg_left (exponent_cap L omega hu.le) hC.le)

end NLAFFTClientBatchedCoreStoppedCappedRate
