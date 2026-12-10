module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedUniformExecutionWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedCappedRate
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedRateEnvelope
open NLABatchedCoreStoppedClosedRate NLABatchedCoreStoppedRoot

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
            (rootClock (2^16) q R L depth:ℝ) ≤ C*targetEnvelope L := by
  obtain ⟨q,R,scheme,hq,_hRank,omega,C,_ho,hu,hC,hClock⟩:=exists_fixed_root_clock
  refine ⟨q,R,scheme,C,hq,hC,?_⟩
  intro L depth hDepth ha hw
  exact (hClock L depth hDepth ha hw).trans
    (mul_le_mul_of_nonneg_left (exponent_cap L omega hu.le) hC.le)

end NLABatchedCoreStoppedCappedRate
