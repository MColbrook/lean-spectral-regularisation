module

/- Attributed logarithmic adaptation of BatchedGeneralQQuotientRuntimeWork.lean; original
SHA256 5ce0d45fb3a049ffaea4c571085cb99f87c3f1e3d3037521c1ce736f840ba4aa. Uses the checked
quotient-FFT clocks at fixed32, a literal linear degree and retained logarithms. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQFixedSchemeClockWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientRuntime
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedCoreArbitraryLogScale
open NLAFFTClientBatchedGeneralQLiftRuntime NLAFFTClientScalarLogBounds

def modelClock (K q R : ℕ) (L : Layout) : ℕ:=
  L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+
    NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock K q R L.n L.width (preparationBase L)+
      NLAFFTClientBatchedGeneralQLiftRuntime.modelClock K q R (liftLayout L)+88

theorem count_linear (n : ℕ) (hn : 0<n) : (n+2:ℕ) ≤ (9:ℝ)*(n:ℝ) := by
  exact_mod_cast (show n+2≤9*n by omega)

theorem envelope_ge (L : Layout) (hn : 0<L.n) :
    (L.n:ℝ)*(max (max 1 L.width) L.rhs:ℝ) ≤ sourceEnvelope (liftLayout L) := by
  let T : NLAFFTClientBatchedCoreTwoProductData.Layout:=
    {NLAFFTClientBatchedGeneralQLiftData.coreLayout (liftLayout L) with halfPrecision:=L.n}
  have h:=NLAFFTClientBatchedCoreArbitraryClockEnvelope.envelope_ge T hn
  change (L.n:ℝ)*(max (max 1 L.width) L.rhs:ℝ) ≤ sourceEnvelope (liftLayout L) at h
  exact h

theorem exists_uniform_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,
      2 ≤ q ∧ q*q ≤ R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧
      ∀ L : Layout,0<L.n → L.width ≤ 16*L.n →
        (modelClock 32 q R L:ℝ) ≤ C*sourceEnvelope (liftLayout L) := by
  obtain ⟨q,R,scheme,Cp,Cl,hq,hr,hGap,hCp,hCl,hPrep,hLift⟩:=
    NLAFFTClientBatchedGeneralQFixedSchemeClock.exists_shared_scheme_rates
  refine ⟨q,R,scheme,18*Cp+Cl+144,hq,hr,hGap,by positivity,?_⟩
  intro L hn hw
  let B : ℕ:=max (max 1 L.width) L.rhs
  have hB1 : 1≤B:=(Nat.le_max_left 1 L.width).trans (Nat.le_max_left _ _)
  have hBW : L.width≤B:=(Nat.le_max_right 1 L.width).trans (Nat.le_max_left _ _)
  have hBR : L.rhs≤B:=Nat.le_max_right _ _
  have hW : (L.width+1:ℕ)≤(2:ℝ)*(B:ℝ):=by exact_mod_cast (show L.width+1≤2*B by omega)
  have hF0 : 0≤logSix L.n:=by dsimp only [logSix];positivity
  have hBcast : (B:ℝ)=max (max 1 (L.width:ℝ)) (L.rhs:ℝ) := by
    simp only [B,Nat.cast_max,Nat.cast_one]
  have hF : (logSize (L.n+2):ℝ)^5 ≤ logSix L.n := by
    have hJ : (1:ℝ) ≤ logSize (L.n+2) := by
      exact_mod_cast (show 1≤logSize (L.n+2) from (by decide : 1≤8).trans (logSize_ge _))
    dsimp only [logSix]
    exact pow_le_pow_right₀ hJ (by decide)
  have hp:=count_linear L.n hn
  have hPart : logSix L.n*(L.n:ℝ)*(B:ℝ)≤sourceEnvelope (liftLayout L) := by
    dsimp only [sourceEnvelope,liftLayout]
    rw [hBcast]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hPrepBound : (NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock 32 q R
      L.n L.width (preparationBase L):ℝ)≤18*Cp*sourceEnvelope (liftLayout L) := by
    calc
      _ ≤ Cp*(L.width+1:ℕ)*(logSize (L.n+2):ℝ)^5*
          (L.n+2:ℕ):=hPrep L.n L.width (preparationBase L)
      _ ≤ Cp*(2*(B:ℝ))*logSix L.n*(9*(L.n:ℝ)) := by gcongr
      _ = 18*Cp*(logSix L.n*(L.n:ℝ)*(B:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPart (by positivity)
  have hLiftBound:=hLift (liftLayout L) hn hw
  have hSum : L.width+L.rhs≤2*B:=by omega
  have hTerm : 11*L.n+17≤28*L.n:=by omega
  have hm:=Nat.mul_le_mul hSum hTerm
  have hMass : 1≤L.n*B:=Nat.mul_pos hn hB1
  have hLinearNat : L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+88≤144*L.n*B := by
    nlinarith only [hm,hMass]
  have hLinear : ((L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+88:ℕ):ℝ)≤
      144*sourceEnvelope (liftLayout L) := by
    have h : ((L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+88:ℕ):ℝ)≤144*(L.n:ℝ)*(B:ℝ):=by exact_mod_cast hLinearNat
    have he : (L.n:ℝ)*(B:ℝ)≤sourceEnvelope (liftLayout L) := by
      simpa only [B,Nat.cast_max,Nat.cast_one] using envelope_ge L hn
    nlinarith only [h,he]
  have hEq : (modelClock 32 q R L:ℝ)=
      (NLAFFTClientBatchedGeneralQPreparationExecution.preparationClock 32 q R L.n L.width (preparationBase L):ℝ)+
        (NLAFFTClientBatchedGeneralQLiftRuntime.modelClock 32 q R (liftLayout L):ℝ)+
          ((L.width*(11*L.n+17)+L.rhs*(11*L.n+17)+88:ℕ):ℝ) := by
    simp only [modelClock,Nat.cast_add]
    ring
  rw [hEq]
  nlinarith only [hPrepBound,hLiftBound,hLinear]

end NLAFFTClientBatchedGeneralQQuotientRuntime
