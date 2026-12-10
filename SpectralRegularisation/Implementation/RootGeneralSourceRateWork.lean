module

public import SpectralRegularisation.Implementation.RootGeneralSourceInverseWork
public import SpectralRegularisation.Implementation.RootGeneralTransformRateWork
public import SpectralRegularisation.Implementation.RootGeneralCofactorEnvelopeWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateRuntimeWork

@[expose] public section

/-! Both original ranks enter the change-of-reference clock through
their common cap. The same fixed multiplication scheme and FFT estimate
serve the cofactor selection, basis construction and structured inverse. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootGeneralGenerator
open NLARootGeneralAuxiliaryLayout NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateRuntime NLAFFTClientBatchedCoreArbitraryLogScale

theorem source_extra (q R s S query B : ℕ) (g : Layout) (hn : 1≤g.n) (hr : g.r≤g.n) :
    let b:=NLALocalIterationCandidateProgram.cofactorEnd g.n g.r s S B
    sourceInverseClock q R g.n g.r s S query B g ≤
      NLAFFTClientResolventCofactorPairProgram.clock 32 g.n g.r s g.n query+
        wholeClock 32 q R g.n g.r g.n (scratchBase g.n g.r s b)+wholeClock 32 q R g.n s g.n (scratchBase g.n g.r s b)+
        transformInverseClock q R g+10000*g.n^2 := by
  have nr:=Nat.mul_le_mul_left g.n hr
  have rn:=Nat.mul_le_mul_right g.n hr
  have nn:=Nat.mul_le_mul_left g.n hn
  dsimp only [sourceInverseClock,NLALocalIterationCandidateProgram.clock]
  rw [clock_split]
  dsimp only [transposePart,NLAOrdinaryRectangularTransposeProgram.transposeClock,NLARootStoredColumnDivision.clock]
  nlinarith only [nr,rn,nn,hn,hr]

theorem source_inverse_rate_of_clock (q R : ℕ) (CF : ℝ) (hq : 2≤q) (rank : q*q≤R)
    (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ ∀ (g : Layout) (s k S query B : ℕ),1≤g.n → g.r≤k → s≤k → k≤g.n →
      (sourceInverseClock q R g.n g.r s S query B g:ℝ) ≤ C*(adoptionEnvelope g.n k+cofactorWeight g.n k) := by
  obtain ⟨CT,hT,tr⟩:=transform_inverse_rate_of_clock q R CF hq rank gap hF fft
  let CC:ℝ:=10000+6*(NLALocalIterationQueryTableLog.tableConstant:ℝ)
  refine ⟨14000+2*CF+CT+CC,by dsimp only [CC];positivity,?_⟩
  intro g s k S query B hn hr hs hk
  let b:=NLALocalIterationCandidateProgram.cofactorEnd g.n g.r s S B
  let E:=adoptionEnvelope g.n k
  let M:=cofactorWeight g.n k
  have dc : (NLAFFTClientResolventCofactorPairProgram.clock 32 g.n g.r s g.n query:ℝ) ≤ 4000*E+CC*M :=
    cofactor_pair_rate _ _ _ _ _ hn hr hs hk
  have fc (w : ℕ) (hw : w≤k) : (wholeClock 32 q R g.n w g.n (scratchBase g.n g.r s b):ℝ) ≤ CF*E := by
    apply (fft _ _ _ _ hn (by have:=hw.trans hk;omega)).trans
    exact mul_le_mul_of_nonneg_left (cauchy_envelope_bound _ _ _ _ hn hk (hw.trans (le_max_right _ _)) le_rfl) hF.le
  have tc : (transformInverseClock q R g:ℝ) ≤ CT*E :=
    (tr g hn (hr.trans hk)).trans (mul_le_mul_of_nonneg_left (adoptionEnvelope_mono _ _ _ hr) hT.le)
  have totalBound:=(Nat.cast_le (α:=ℝ)).2 (source_extra q R s S query B g hn (hr.trans hk))
  push_cast at totalBound
  have ar : (g.n:ℝ)^2 ≤ E:=area_le_envelope _ _
  have e0 : 0≤E := (sq_nonneg _).trans ar
  have m0 : 0≤M := by
    dsimp only [M,cofactorWeight]
    have lo:=logSix_ge_one g.n
    positivity
  have cc0 : 0≤CC:=by dsimp only [CC];positivity
  change _ ≤ (14000+2*CF+CT+CC)*(E+M)
  dsimp only [b] at fc
  nlinarith only [totalBound,dc,fc g.r hr,fc s hs,tc,ar,mul_nonneg cc0 e0,
    mul_nonneg hF.le m0,mul_nonneg hT.le m0,m0]

end NLARootGeneralGenerator
end
