module

/- Attributed logarithmic adaptation of BatchedGeneralQFixedSchemeClockWork.lean; original
SHA256 4f8c9f404f4749657e9fb43b969bcf197462531118752974bb881bed4a711f40. Uses the checked
quotient-FFT clocks at fixed32, a literal linear degree and retained logarithms. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationRuntimeWork

@[expose] public section

/-! A single unconditional rational scheme supplies BOTH preparation and
lift clocks. Neither a runtime backend choice nor two unrelated existential
schemes are used when the actual clients are composed. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQFixedSchemeClock
open NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftRuntime NLAFFTClientScalarLogBounds

theorem fixed_lift_clock (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ L : Layout,0<L.n → L.width ≤ 16*L.n →
      (modelClock 32 q R L:ℝ) ≤ C*sourceEnvelope L := by
  obtain ⟨omega,C,ho,hu,hC,hRoot⟩:=
    NLAFFTClientBatchedCoreStoppedClosedRate.fixed_root_clock q R hq hRank hGap
  have ht : ∀ (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (depth : ℕ),
      L.halfPrecision=2^depth → L.alpha ≤ L.halfPrecision → L.weightCount ≤ L.halfPrecision →
      (NLAFFTClientBatchedCoreStoppedRoot.rootClock 32 q R L depth:ℝ) ≤
        C*NLAFFTClientBatchedCoreStoppedCappedRate.targetEnvelope L := by
    intro L d hd ha hm
    exact (hRoot L d hd ha hm).trans (mul_le_mul_of_nonneg_left
      (NLAFFTClientBatchedCoreStoppedCappedRate.exponent_cap L omega hu.le) hC.le)
  let D : ℝ:=16384*C+2500
  have hD : 0<D := by dsimp only [D];positivity
  refine ⟨D*16384,by positivity,?_⟩
  intro L hn hw
  obtain ⟨hN,hW,hm,hP⟩:=core_rate_domain L hw
  have hc:=NLAFFTClientBatchedCoreArbitraryRuntime.clock_from_root q R C hC ht (coreLayout L) hN hW hm hP
  have he:=extra_clock_bound L
  have hs:=envelope_scale L hn
  calc
    (modelClock 32 q R L:ℝ) ≤ D*NLAFFTClientBatchedCoreArbitraryClockEnvelope.sourceEnvelope (coreLayout L) := by
      simp only [modelClock,Nat.cast_add]
      dsimp only [D]
      nlinarith only [hc,he]
    _ ≤ D*(16384*sourceEnvelope L) := mul_le_mul_of_nonneg_left hs hD.le
    _ = _ := by ring

theorem exists_shared_scheme_rates :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ Cp Cl : ℝ,
      2 ≤ q ∧ q*q ≤ R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<Cp ∧ 0<Cl ∧
      (∀ n width base : ℕ,
        (NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock 32 q R n width base:ℝ) ≤
          Cp*(width+1:ℕ)*(logSize (n+2):ℝ)^5*
            (n+2:ℕ)) ∧
      (∀ L : Layout,0<L.n → L.width ≤ 16*L.n →
        (modelClock 32 q R L:ℝ) ≤ Cl*sourceEnvelope L) := by
  obtain ⟨q,R,hq,hr,hGap,⟨scheme⟩⟩:=NLAFastRationalScheme.exists_fast_rational_scheme
  have hRank : q*q ≤ R := by simpa only [pow_two] using hr
  obtain ⟨Cp,hCp,hPrep⟩:=NLAFFTClientBatchedGeneralQPreparationRuntime.preparation_clock_bound
    q R hq hRank hGap
  obtain ⟨Cl,hCl,hLift⟩:=fixed_lift_clock q R hq hRank hGap
  exact ⟨q,R,scheme,Cp,Cl,hq,hRank,hGap,hCp,hCl,hPrep 32,hLift⟩

end NLAFFTClientBatchedGeneralQFixedSchemeClock
