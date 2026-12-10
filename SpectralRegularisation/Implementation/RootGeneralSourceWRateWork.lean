module

public import SpectralRegularisation.Implementation.RootGeneralSourceWWork
public import SpectralRegularisation.Implementation.RootGeneralSourceRateWork

@[expose] public section

/-! The cost of actually writing the updated inverse uses the same fixed
multiplication scheme as the preceding cofactor and inverse computations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open NLARootGeneralGenerator NLARootGeneralAuxiliaryLayout NLAFFTClientCauchyDenseTailData
  NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale

theorem write_w_overhead (q R : ℕ) (g : Layout) (a : ℕ) (hn : 1≤g.n) :
    14+recoveryClock q R g.n a+originalWClock q R g a ≤
      wholeClock 32 q R g.n 1 g.n (firstTransposeAddr g.n a)+
      wholeClock 32 q R g.n 1 g.n (coordinateInverseAddr g.n a)+
      wholeClock 32 q R g.n g.r g.n (wEnd g a)+
      NLADenseSkinnyRoot.rootClock q R g.n g.r+NLASkinnyDenseProgram.rootClock q R g.n g.r+
      300*g.n^2 := by
  have nn:=Nat.mul_le_mul_left g.n hn
  dsimp only [recoveryClock,originalWClock,NLAOrdinaryRectangularTransposeProgram.transposeClock]
  nlinarith only [nn,hn]

theorem write_w_rate_of_clock (q R : ℕ) (CF : ℝ) (hq : 2≤q) (rank : q*q≤R)
    (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ ∀ (g : Layout) (a k : ℕ),1≤g.n → g.r≤k → k≤g.n →
      ((14+recoveryClock q R g.n a+originalWClock q R g a:ℕ):ℝ) ≤ C*adoptionEnvelope g.n k := by
  obtain ⟨ωD,hD2,hDp,CD,hD,dense⟩:=NLADenseSkinnyRuntime.rootClock_strict_exponent q R (119/50:ℝ) hq rank gap
  obtain ⟨ωS,hS2,hSp,CS,hS,skinny⟩:=NLASkinnyDenseRuntime.rootClock_strict_exponent q R (119/50:ℝ) hq rank gap
  refine ⟨3*CF+3*CD+3*CS+300,by positivity,?_⟩
  intro g a k hn hr hk
  let E:=adoptionEnvelope g.n k
  have fc (w b : ℕ) (hw : w≤max 1 k) :
      (wholeClock 32 q R g.n w g.n b:ℝ) ≤ CF*E :=
    (fft _ _ _ _ hn (by have:=hw.trans (max_le hn hk);omega)).trans
      (mul_le_mul_of_nonneg_left (cauchy_envelope_bound _ _ _ _ hn hk hw le_rfl) hF.le)
  have hw : g.r≤16*max 1 g.n := by have:=hr.trans hk;have:=le_max_right 1 g.n;omega
  have d:= (dense g.n g.r hw).trans (mul_le_mul_of_nonneg_left
    (skinny_envelope_bound g.n k g.r hn (by omega) hD2 hDp.le) hD.le)
  have s:= (skinny g.n g.r hw).trans (mul_le_mul_of_nonneg_left
    (skinny_envelope_bound g.n k g.r hn (by omega) hS2 hSp.le) hS.le)
  have area:=area_le_envelope g.n k
  have ov:=(Nat.cast_le (α:=ℝ)).2 (write_w_overhead q R g a hn)
  push_cast at ov ⊢
  change _ ≤ _*E
  change _ ≤ CD*(3*E) at d
  change _ ≤ CS*(3*E) at s
  change (g.n:ℝ)^2 ≤ E at area
  linarith only [ov,fc 1 (firstTransposeAddr g.n a) (le_max_left _ _),
    fc 1 (coordinateInverseAddr g.n a) (le_max_left _ _),
    fc g.r (wEnd g a) (hr.trans (le_max_right _ _)),d,s,area]

theorem source_w_rate_of_clock (q R : ℕ) (CF : ℝ) (hq : 2≤q) (rank : q*q≤R)
    (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ ∀ (g : Layout) (s k S query B a : ℕ),1≤g.n → g.r≤k → s≤k → k≤g.n →
      ((sourceInverseClock q R g.n g.r s S query B g+14+recoveryClock q R g.n a+
        originalWClock q R g a:ℕ):ℝ) ≤ C*(adoptionEnvelope g.n k+cofactorWeight g.n k) := by
  obtain ⟨CI,hi,old⟩:=source_inverse_rate_of_clock q R CF hq rank gap hF fft
  obtain ⟨CW,hw,wr⟩:=write_w_rate_of_clock q R CF hq rank gap hF fft
  refine ⟨CI+CW,by positivity,?_⟩
  intro g s k S query B a hn hr hs hk
  have hI:=old g s k S query B hn hr hs hk
  have hW:=wr g a k hn hr hk
  have hM : 0≤cofactorWeight g.n k := by
    unfold cofactorWeight
    have:=logSix_ge_one g.n
    positivity
  push_cast at hW ⊢
  nlinarith only [hW,hI,mul_nonneg hw.le hM]

end NLARootGeneralInverse
end
