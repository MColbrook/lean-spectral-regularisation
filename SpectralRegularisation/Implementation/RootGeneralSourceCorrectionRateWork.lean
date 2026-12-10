module

public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionRateWork
public import SpectralRegularisation.Implementation.RootGeneralSourceWRateWork

@[expose] public section

/-! A single charged change-of-reference program, with a fixed rational
multiplication scheme and a constant uniform over all dimensions, ranks,
addresses, data, approximation budgets and successful executions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData
  NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale
open scoped Matrix.Norms.L2Operator

theorem source_correction_rate_of_clock (q R : ℕ) (CF : ℝ) (hq : 2≤q) (rank : q*q≤R)
    (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ ∀ (g : Layout) (s k S query B F X W anchor : ℕ),1≤g.n → g.r≤k → s≤k → k≤g.n →
      ((sourceInverseClock q R g.n g.r s S query B g+14+recoveryClock q R g.n anchor+
        originalWClock q R g anchor+1+correctionClock q R (sourceCorrectionLayout g s F S X W anchor):ℕ):ℝ) ≤
        C*(adoptionEnvelope g.n k+cofactorWeight g.n k) := by
  obtain ⟨CW,hw,old⟩:=source_w_rate_of_clock q R CF hq rank gap hF fft
  obtain ⟨CC,hc,cor⟩:=correction_clock_rate q R hq rank gap
  refine ⟨CW+CC+1,by positivity,?_⟩
  intro g s k S query B F X W anchor hn hr hs hk
  have wr:=old g s k S query B anchor hn hr hs hk
  have cr:=cor (sourceCorrectionLayout g s F S X W anchor) k hn hr hs hk
  have nn : (1:ℝ)≤g.n := by exact_mod_cast hn
  have area:=area_le_envelope g.n k
  have cm : 0≤cofactorWeight g.n k := by
    unfold cofactorWeight
    have:=logSix_ge_one g.n
    positivity
  change _ ≤ CC*(adoptionEnvelope g.n k+cofactorWeight g.n k) at cr
  push_cast at wr ⊢
  nlinarith only [wr,cr,area,nn,sq_nonneg ((g.n:ℝ)-1),cm]

def FastCorrectedAdoption {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (C : ℝ) : Prop :=
  ∀ {n r s lambda Q F S query X W B : ℕ} (D : SourceData n r s) (a : MachineState), a.pc=0 →
    NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a →
    Stored D lambda Q F S X W a → NLARootGeneralCandidate.Live n r s lambda Q F S query X W B →
    Function.Injective D.eigenvals → ∀ η : ℝ,0≤η → η≤1 →
    (∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) →
    ∃ ticks f,execute (sourceCorrectionProgram sch) ticks a=some f ∧ Halted (sourceCorrectionProgram sch) f ∧
      (ticks:ℝ) ≤ C*(adoptionEnvelope n (max r s)+cofactorWeight n (max r s)) ∧ Prefix B a f ∧
      f.indices 129000=n ∧ f.indices 129001=r ∧ f.indices 129002=s ∧ f.indices 129007=query ∧
      B≤bank f 46 ∧ bank f 46≤bank f 53 ∧ f.indices 129011+2*n*n≤bank f 46 ∧ bank f 45+2*n*n≤bank f 46 ∧
      bank f 53+2*n*n=bank f 54 ∧
      let z:=vectorWords n a.memory query
      let Xp:=rawMatrix f.memory (f.indices 129011) n n
      let Wp:=rawMatrix f.memory (bank f 45) n n
      let Δ:=rawMatrix f.memory (bank f 53) n n
      Wp*Xp=1 ∧ Xp*Wp=1 ∧ ‖Wp‖ ≤ 2*D.H^(32*n) ∧ Δ=(Xp*diagonal z-D.B*Xp)*Wp ∧
      Real.sqrt (frobeniusSquared Δ) ≤ η ∧ D.B+Δ=Xp*diagonal z*Wp ∧ (D.B+Δ)*Xp=Xp*diagonal z

theorem corrected_source_bounded {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (CF : ℝ)
    (hq : 2≤q) (rank : q*q≤R) (gap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) (hF : 0<CF)
    (fft : ∀ n w cols base : ℕ,0<n → w≤16*n →
      (wholeClock 32 q R n w cols base:ℝ) ≤ CF*envelope n w cols) :
    ∃ C : ℝ,0<C ∧ FastCorrectedAdoption sch C := by
  obtain ⟨C,hC,bound⟩:=source_correction_rate_of_clock q R CF hq rank gap hF fft
  refine ⟨C,hC,?_⟩
  intro n r s lambda Q F S query X W B D a pc inputs stored live old η hη hη1 fine
  obtain ⟨t,u,c,f,choice,ex,hh,_,_,ct,bk,addresses,mem,bc,xc,math⟩:=
    corrected_source sch hq D a pc inputs stored live old η hη hη1 fine
  let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
  let k:=max r s
  have hn : 1≤g.n := by change 1≤n;have:=D.dimension;omega
  have cBound:=bound g s k S query B F X W (outputEnd g) hn (le_max_left _ _) (le_max_right _ _)
    (max_le D.rightRank D.leftRank)
  refine ⟨t,f,ex,hh,((Nat.cast_le (α:=ℝ)).2 ct).trans cBound,mem,addresses.order,addresses.rightRank,
    addresses.leftRank,addresses.query,?_,?_,?_,?_,?_,math⟩
  · rw [bk.base];exact bc
  · rw [bk.base,bk.delta]
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩:=bounds (sourceCorrectionLayout g s F S X W (outputEnd g))
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  · rw [addresses.basis,bk.base];exact xc
  · rw [bk.w,bk.base];rfl
  · rw [bk.delta,bk.endPtr];rfl

theorem uniform_corrected_adoption :
    ∃ q R : ℕ, ∃ sch : NLAFixedRankMatrix.Scheme q R, ∃ C : ℝ,
      2≤q ∧ q*q≤R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧ FastCorrectedAdoption sch C := by
  obtain ⟨q,R,sch,CF,hq,rank,gap,hF,fft⟩:=exists_uniform_clock
  obtain ⟨C,hC,runs⟩:=corrected_source_bounded sch CF hq rank gap hF fft
  exact ⟨q,R,sch,C,hq,rank,gap,hC,runs⟩

end NLARootGeneralGenerator
end
