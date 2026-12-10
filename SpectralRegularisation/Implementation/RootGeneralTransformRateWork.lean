module

public import SpectralRegularisation.Implementation.RootGeneralTransformInverseWork
public import SpectralRegularisation.Implementation.RootGeneralTransformEnvelopeWork
public import SpectralRegularisation.Implementation.RootGeneralWideInverseRuntimeWork

@[expose] public section

/-! The charged algorithm computing the auxiliary inverse has a common
rectangular-product bound, including the boundary ranks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootGeneralGenerator
open NLARootGeneralAuxiliaryLayout NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAUniformThinProductRuntime

theorem transform_overhead (q R : ℕ) (g : Layout) (hn : 1≤g.n) (hr : g.r≤g.n) :
    transformInverseClock q R g ≤
      wholeClock 32 q R g.n 1 g.n g.coordinates+wholeClock 32 q R g.n g.r g.n g.auxiliary+
      wholeClock 32 q R g.n 1 g.n g.endPtr+wholeClock 32 q R g.n g.r 1 g.leftSum+
      wholeClock 32 q R g.n 1 1 g.leftBlock+wholeClock 32 q R g.n 1 g.r g.rightTop+
      NLASkinnyDenseProgram.rootClock q R g.n 1+NLASkinnyDenseProgram.rootClock q R g.n g.r+
      NLASourceYInverseProgram.clock q R g.n (g.r+2) g.auxiliary (leftOutput g) g.rightTop (outputEnd g)+
      2000*g.n^2 := by
  have nr:=Nat.mul_le_mul_left g.n hr
  have rn:=Nat.mul_le_mul_right g.n hr
  have nn:=Nat.mul_le_mul_left g.n hn
  dsimp only [transformInverseClock,prepareClock,productClock,generatedInverseClock,generatorClock,
    leftClock,rightClock,assemblyClock,NLAOrdinaryRectangularTransposeProgram.transposeClock]
  nlinarith only [nr,rn,nn,hn,hr]

theorem transform_inverse_rate_of_clock (q R : ℕ) (CF : ℝ) (hq : 2≤q) (rank : q*q≤R)
    (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ ∀ g : Layout,1≤g.n → g.r≤g.n →
      (transformInverseClock q R g:ℝ) ≤ C*adoptionEnvelope g.n g.r := by
  obtain ⟨ωS,hS2,hSp,CS,hS,skinny⟩:=NLASkinnyDenseRuntime.rootClock_strict_exponent q R
    (119/50:ℝ) hq rank gap
  obtain ⟨ωI,hI2,hIp,CI,hI,inverse⟩:=wide_recovery_inverse q R (119/50:ℝ) hq rank gap
  refine ⟨6*CF+6*CS+3*CI+2000,by positivity,?_⟩
  intro g hn hr
  let E:=adoptionEnvelope g.n g.r
  have h1:=le_max_left 1 g.r
  have hrr:=le_max_right 1 g.r
  have hw : max 1 g.r ≤ g.n := max_le hn hr
  have fc (w c b : ℕ) (width : w≤max 1 g.r) (cols : c≤g.n) :
      (wholeClock 32 q R g.n w c b:ℝ) ≤ CF*E :=
    (fft _ _ _ _ hn (by have:=width.trans hw;omega)).trans
      (mul_le_mul_of_nonneg_left (cauchy_envelope_bound _ _ _ _ hn hr width cols) hF.le)
  have ss (w : ℕ) (width : w≤max 1 g.r) : (NLASkinnyDenseProgram.rootClock q R g.n w:ℝ) ≤ CS*(3*E) := by
    apply (skinny _ _ (by have:=width.trans hw;have:=le_max_right 1 g.n;omega)).trans
    apply mul_le_mul_of_nonneg_left _ hS.le
    exact skinny_envelope_bound _ _ _ hn (by omega) hS2 hSp.le
  have inv:= (inverse g.n (g.r+2) g.auxiliary (leftOutput g) g.rightTop (outputEnd g)
    (by omega) (all_source_widths _ _ hr)).trans
    (mul_le_mul_of_nonneg_left (skinny_envelope_bound g.n g.r (g.r+2) hn le_rfl hI2 hIp.le) hI.le)
  have ov:=transform_overhead q R g hn hr
  have realov := ((Nat.cast_le (α:=ℝ)).2 ov)
  push_cast at realov
  have area:=area_le_envelope g.n g.r
  change (g.n:ℝ)^2 ≤ E at area
  change _ ≤ CI*(3*E) at inv
  change _ ≤ _*E
  linarith only [realov,fc 1 g.n g.coordinates h1 le_rfl,fc g.r g.n g.auxiliary hrr le_rfl,
    fc 1 g.n g.endPtr h1 le_rfl,fc g.r 1 g.leftSum hrr hn,fc 1 1 g.leftBlock h1 hn,
    fc 1 g.r g.rightTop h1 hr,ss 1 h1,ss g.r hrr,inv,area]

theorem transform_inverse_rate :
    ∃ q R : ℕ, ∃ _scheme : NLAFixedRankMatrix.Scheme q R, ∃ C : ℝ,
      2≤q ∧ q*q≤R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧
      ∀ g : Layout, 1≤g.n → g.r≤g.n →
        (transformInverseClock q R g:ℝ) ≤ C*adoptionEnvelope g.n g.r := by
  obtain ⟨q,R,scheme,CF,hq,rank,gap,hF,fft⟩:=exists_uniform_clock
  obtain ⟨C,hC,all⟩:=transform_inverse_rate_of_clock q R CF hq rank gap hF fft
  exact ⟨q,R,scheme,C,hq,rank,gap,hC,all⟩

end NLARootGeneralGenerator
end
