module

/- Attributed logarithmic-rate adaptation of BatchedCoreArbitraryRuntimeWork.lean; workspace
source SHA256 8382df1a65ad2aadb464da9246b34911f14e8d285a3b357760f982e191b18e52. The actual
code uses the checked quotient-FFT clients with fixed32. The integer coefficient order has a
literal linear factor times logSix; the fixed matrix exponent remains19/50 in the width
factor. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryClockEnvelopeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryRuntime
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreArbitraryExecution
open NLAFFTClientBatchedCoreArbitraryOrderData NLAFFTClientBatchedCoreArbitraryOrderSelection
open NLAFFTClientBatchedCoreArbitraryOrderBounds NLAFFTClientBatchedCoreArbitraryClockEnvelope
open NLAFFTClientBatchedCoreStoppedCappedRate NLAFFTClientBatchedCoreStoppedRoot

/- The static root-clock lemma here is discharged by the unconditional
fixed-scheme theorem below. It is not an input to the executed frontend. -/
theorem clock_from_root (q R : ℕ) (C : ℝ) (hC : 0<C)
    (hRoot : ∀ (L : Layout) (d : ℕ),L.halfPrecision=2^d → L.alpha ≤ L.halfPrecision →
      L.weightCount ≤ L.halfPrecision → (rootClock 32 q R L d:ℝ) ≤ C*targetEnvelope L)
    (L : Layout) (hn : 0<L.halfPrecision) (ha : L.alpha ≤ 16*L.halfPrecision)
    (hm : L.weightCount ≤ L.halfPrecision) (hp : L.outputCount ≤ 16*L.halfPrecision) :
    (clock 32 q R L:ℝ) ≤ (16384*C+2000)*sourceEnvelope L := by
  have hOrder:=order_bounds L
  have hR:=hRoot (core L (precision L)) (depth L) rfl hOrder.2.1 (hm.trans hOrder.1)
  have hE:=core_envelope L hn ha
  have hExtra:=extra_clock_bound L hn ha hp
  have hRootBound : (rootClock 32 q R (core L (precision L)) (depth L):ℝ) ≤
      (16384*C)*sourceEnvelope L := by
    calc
      _ ≤ C*targetEnvelope (core L (precision L)) := hR
      _ ≤ C*(16384*sourceEnvelope L) := mul_le_mul_of_nonneg_left hE hC.le
      _ = _ := by ring
  have heq : clock 32 q R L=rootClock 32 q R (core L (precision L)) (depth L)+extraClock L := by
    dsimp only [clock,extraClock]
    omega
  rw [heq,Nat.cast_add]
  nlinarith only [hRootBound,hExtra]

theorem exists_uniform_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,2 ≤ q ∧ 0<C ∧
      ∀ L : Layout,0<L.halfPrecision → L.alpha ≤ 16*L.halfPrecision →
        L.weightCount ≤ L.halfPrecision → L.outputCount ≤ 16*L.halfPrecision →
          (clock 32 q R L:ℝ) ≤ C*sourceEnvelope L := by
  obtain ⟨q,R,scheme,C,hq,hC,hRoot⟩:=exists_fixed_target_clock
  refine ⟨q,R,scheme,16384*C+2000,hq,by positivity,?_⟩
  intro L hn ha hm hp
  exact clock_from_root q R C hC hRoot L hn ha hm hp

end NLAFFTClientBatchedCoreArbitraryRuntime
