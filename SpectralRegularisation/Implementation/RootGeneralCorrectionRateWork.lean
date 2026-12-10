module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionExecutionWork
public import SpectralRegularisation.Implementation.RootGeneralCofactorEnvelopeWork
public import SpectralRegularisation.Implementation.RootGeneralTransformRateWork
public import SpectralRegularisation.Implementation.UniformThinProductRuntimeWork
public import SpectralRegularisation.Implementation.DenseSkinnyRuntimeWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork

@[expose] public section

/-! The executable correction keeps the dense-order times rank-exponent
cost, and the ordinary r by s by n multiplication fits the change-of-
reference cofactor cost. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootGeneralGenerator
open NLAUniformThinProductRuntime NLAFFTClientBatchedCoreArbitraryLogScale

theorem correction_overhead (q R : ℕ) (g : CorrLayout) (k : ℕ) (hn : 1≤g.n)
    (hr : g.r≤k) (hv : g.v≤k) (hk : k≤g.n) :
    correctionClock q R g ≤
      NLADenseSkinnyRoot.rootClock q R g.n g.r+NLASkinnyDenseProgram.rootClock q R g.n g.v+
      NLASkinnyDenseProgram.rootClock q R g.n g.r+NLAUniformThinProductRoot.rootClock q R g.n g.r+
      2000*g.n^2+100*(g.n+1)*(k+1)^2 := by
  have sc : 80*(g.n+g.v+1)^2 ≤ 80*(g.n+g.n+1)^2 := by gcongr;omega
  have wc : NLAGeneralRectangularProductProgram.clock g.r g.n g.v ≤ 60*(g.n+1)*(k+1)^2 := by
    calc
      _ ≤ 19+k*(g.n*(18*k+24)+8) := by unfold NLAGeneralRectangularProductProgram.clock;gcongr
      _ ≤ _ := by nlinarith
  have nr:=Nat.mul_le_mul_right g.n (hr.trans hk)
  have nn:=Nat.mul_le_mul_left g.n hn
  dsimp only [correctionClock,correctionCoreClock]
  nlinarith only [wc,sc,nr,nn,hn,Nat.zero_le (g.n*k*k),Nat.zero_le (g.n*k),Nat.zero_le (k*k)]

theorem correction_clock_rate (q R : ℕ) (hq : 2≤q) (rank : q*q≤R) (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ (g : CorrLayout) (k : ℕ),1≤g.n → g.r≤k → g.v≤k → k≤g.n →
      (correctionClock q R g:ℝ) ≤ C*(adoptionEnvelope g.n k+cofactorWeight g.n k) := by
  obtain ⟨ωD,hD,hDp,CD,hd,dense⟩:=NLADenseSkinnyRuntime.rootClock_strict_exponent q R (119/50:ℝ) hq rank gap
  obtain ⟨ωS,hS,hSp,CS,hs,skinny⟩:=NLASkinnyDenseRuntime.rootClock_strict_exponent q R (119/50:ℝ) hq rank gap
  obtain ⟨ωT,hT,hTp,CT,ht,thin⟩:=NLAUniformThinProductRuntime.rootClock_strict_exponent q R (119/50:ℝ) hq rank gap
  refine ⟨2000+3*CD+6*CS+3*CT+200,by positivity,?_⟩
  intro g k hn hr hv hk
  let E:=adoptionEnvelope g.n k
  let B:=cofactorWeight g.n k
  have wide (w : ℕ) (h : w≤k) : w≤16*max 1 g.n := by have:=le_max_right 1 g.n;omega
  have env (w : ℕ) (h : w≤k) (ω : ℝ) (lo : 2<ω) (hi : ω<119/50) : sizeWeight g.n w ω ≤ 3*E :=
    skinny_envelope_bound _ _ _ hn (by omega) lo hi.le
  have dc:= (dense g.n g.r (wide _ hr)).trans (mul_le_mul_of_nonneg_left (env _ hr _ hD hDp) hd.le)
  have s1:= (skinny g.n g.v (wide _ hv)).trans (mul_le_mul_of_nonneg_left (env _ hv _ hS hSp) hs.le)
  have s2:= (skinny g.n g.r (wide _ hr)).trans (mul_le_mul_of_nonneg_left (env _ hr _ hS hSp) hs.le)
  have tc:= (thin g.n g.r (wide _ hr)).trans (mul_le_mul_of_nonneg_left (env _ hr _ hT hTp) ht.le)
  have ov:=(Nat.cast_le (α:=ℝ)).2 (correction_overhead q R g k hn hr hv hk)
  push_cast at ov
  have area : (g.n:ℝ)^2 ≤ E:=area_le_envelope _ _
  have ep : 0≤E := (sq_nonneg _).trans area
  have n1 : (1:ℝ)≤g.n:=by exact_mod_cast hn
  have n2 : (g.n:ℝ)+1≤2*(g.n:ℝ):=by linarith
  have l1:=logSix_ge_one g.n
  have ln:=mul_le_mul_of_nonneg_right l1 (Nat.cast_nonneg g.n)
  have pp : ((k:ℝ)+1)^2≤((k:ℝ)+1)^5 :=
    pow_le_pow_right₀ (by have:=Nat.cast_nonneg (α:=ℝ) k;linarith) (by decide)
  have p2:=mul_le_mul n2 pp (by positivity) (by positivity)
  have p5:=mul_le_mul_of_nonneg_right ln (by positivity : 0≤((k:ℝ)+1)^5)
  have n5 : ((g.n:ℝ)+1)*((k:ℝ)+1)^2≤2*B:=by
    dsimp only [B,cofactorWeight];nlinarith only [p2,p5]
  have bp : 0≤B:=by dsimp only [B,cofactorWeight];positivity
  change _ ≤ (2000+3*CD+6*CS+3*CT+200)*(E+B)
  nlinarith only [ov,dc,s1,s2,tc,area,n5,mul_nonneg hd.le bp,mul_nonneg hs.le bp,mul_nonneg ht.le bp,ep,bp]

end NLARootGeneralGenerator
end
