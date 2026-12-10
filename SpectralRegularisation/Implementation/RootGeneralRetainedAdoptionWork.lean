module

public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionRateWork
public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionFactorsWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionDiscriminantWork

@[expose] public section

/-! From matched root approximations, the charged change of reference outputs a
low-rank correction, its two rectangular factors, an eigensystem and its
inverse, and retains nine tenths of the old characteristic discriminant. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData
  NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale
open scoped Matrix.Norms.L2Operator

def FastRetainedAdoption {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (C : ℝ) : Prop :=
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
      Real.sqrt (frobeniusSquared Δ) ≤ η ∧ D.B+Δ=Xp*diagonal z*Wp ∧ (D.B+Δ)*Xp=Xp*diagonal z ∧
      (9/10:ℝ)*‖D.B.charpoly.discr‖ ≤ ‖(D.B+Δ).charpoly.discr‖ ∧
      Δ=rawMatrix f.memory (bank f 47) n r*rawMatrix f.memory (bank f 52) r n ∧ Δ.rank≤r

theorem retained_adoption_of_corrected {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (hq : 2≤q) {C : ℝ} (ready : FastCorrectedAdoption sch C) : FastRetainedAdoption sch C := by
  intro n r s lambda Q F S query X W B D a pc inputs stored live old η hη hη1 fine
  obtain ⟨ticks,f,ex,hh,rate,mem,ord,rightRank,leftRank,qptr,front,spaces,basespan,winvspan,deltaend,
    wx,xw,wnorm,formula,frob,diag,eigs⟩:=ready D a pc inputs stored live old η hη hη1 fine
  let z:=vectorWords n a.memory query
  let Xp:=rawMatrix f.memory (f.indices 129011) n n
  let Wp:=rawMatrix f.memory (bank f 45) n n
  let Δ:=rawMatrix f.memory (bank f 53) n n
  have retained:=corrected_discriminant D z η hη1 fine Δ Xp Wp wx diag
  have factors:=corrected_source_factors sch hq D a pc inputs stored live old η hη hη1 fine ex hh
  exact ⟨ticks,f,ex,hh,rate,mem,ord,rightRank,leftRank,qptr,front,spaces,basespan,winvspan,
    deltaend,wx,xw,wnorm,formula,frob,diag,eigs,retained,factors⟩

theorem uniform_retained_adoption :
    ∃ q R : ℕ, ∃ sch : NLAFixedRankMatrix.Scheme q R, ∃ C : ℝ,
      2≤q ∧ q*q≤R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧ FastRetainedAdoption sch C := by
  obtain ⟨q,R,sch,C,hq,rank,gap,hC,ready⟩:=uniform_corrected_adoption
  exact ⟨q,R,sch,C,hq,rank,gap,hC,retained_adoption_of_corrected sch hq ready⟩

end NLARootGeneralGenerator
end
