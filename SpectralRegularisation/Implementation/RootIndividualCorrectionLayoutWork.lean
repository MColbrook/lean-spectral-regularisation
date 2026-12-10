module

public import SpectralRegularisation.Implementation.RootIndividualCandidateDataWork
public import SpectralRegularisation.Implementation.RootMatchedReferenceDimensionWork
public import SpectralRegularisation.Implementation.RootGeneralAdoptedReferenceWork

@[expose] public section

/-! Match roots, then perform the general correction with the true
normalized rank-one arrays. The reported eigensystem and correction
are read from the final machine, and all three executions are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAIndividualMatrixVector NLARootGeneralGenerator NLARootGeneralCandidate NLARootIndividualCoordinateCall
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLARootGeneralInverse
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAResolventTrueVectors
  NLAFFTClientStoredCandidatePrefix NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAFFTClientBatchedCoreArbitraryLogScale NLALocalIterationImplicitReference
open scoped BigOperators Matrix.Norms.L2Operator

theorem corrected_matched_layout {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ}
    (ready : FastRetainedAdoption sch C) (a : MachineState) (p : Parameters) (D : SourceData p.n 1 1)
    (geo : Geometry a) (hn : order a=p.n) (hL : a.indices 91010=p.L) (oh : D.H=H p)
    (mat : HEq (currentMatrix a) D.B) (loc : Located D a) (old : Function.Injective D.eigenvals) :
    ∃ (t u : ℕ) (b f : MachineState),
      execute NLARootAdoptionRoot.rootProgram t {a with pc:=0}=some b ∧ Halted NLARootAdoptionRoot.rootProgram b ∧
      execute (sourceCorrectionProgram sch) u {(candidateReady b) with pc:=0}=some f ∧ Halted (sourceCorrectionProgram sch) f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {a with pc:=0} ∧ (u:ℝ) ≤ C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧
      Prefix (b.indices 31) b f ∧
      f.indices 129000=p.n ∧ f.indices 129007=b.indices 96081 ∧ b.indices 31≤bank f 46 ∧
      bank f 46≤bank f 53 ∧ f.indices 129011+2*p.n*p.n≤bank f 46 ∧ bank f 45+2*p.n*p.n≤bank f 46 ∧
      bank f 53+2*p.n*p.n=bank f 54 ∧
      let val:=vectorWords p.n b.memory (b.indices 96081)
      let X:=rawMatrix f.memory (f.indices 129011) p.n p.n
      let W:=rawMatrix f.memory (bank f 45) p.n p.n
      let Δ:=rawMatrix f.memory (bank f 53) p.n p.n
      Δ=rawMatrix f.memory (bank f 47) p.n 1*rawMatrix f.memory (bank f 52) 1 p.n ∧
      W*X=1 ∧ X*W=1 ∧ D.B+Δ=X*diagonal val*W ∧ Real.sqrt (frobeniusSquared Δ)≤eta p ∧ Δ.rank≤1 ∧
      (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖(D.B+Δ).charpoly.discr‖ ∧ Function.Injective val ∧
      (D.B+Δ).charpoly.Separable ∧ ∀ E : CMatrix p.n,potential p (corrected ⟨D.B,E⟩ Δ)≥potential p ⟨D.B,E⟩-1/4 := by
  obtain ⟨t,b,D',eb,hb,ct,hr,_,db,dx,dw,dl,dq,df,ds,dh,_,_,fine⟩:=matched_source_at_dimension
    a p D geo hn rfl hL oh mat
  have loc' : Located D' a:={loc with stored:=
    ⟨loc.stored.nodes.trans dl.symm,loc.stored.q.trans dq.symm,loc.stored.f.trans df.symm,
      loc.stored.leftFactor.trans ds.symm,loc.stored.x.trans dx.symm,loc.stored.w.trans dw.symm⟩}
  obtain ⟨inp,stored,live⟩:=located_data hn hr loc'
  let c:={(candidateReady b) with pc:=0}
  have cm : c.memory=b.memory:=(candidate_exec b).2.2
  have inp0 : NLALocalIterationCandidateData.Inputs _ _ _ _ _ _ _ _ _ _ _ c:={inp with}
  have st0 : Stored D' _ _ _ _ _ _ c:={stored with}
  have inj : Function.Injective D'.eigenvals:=dl ▸ old
  have hη:= (eta_positive p).le
  have η1:=NLARootAdoptionGeometryBridge.eta_le_one p
  have near (i : Fin p.n) : ‖vectorWords p.n c.memory (b.indices 96081) i-D'.μ i‖≤eta p*D'.H⁻¹^(100*p.n):=by
    rw [cm];exact fine i
  obtain ⟨u,f,ef,hf,ct',pref,ord,_,_,query,front,spans,bx,bw,bend,wx,xw,_,_,frob,spec,_,ret,factors,rank⟩:=
    ready D' c rfl inp0 st0 live inj (eta p) hη η1 near
  have post (E : CMatrix p.n):=halted_adoption_reference p sch ready D' E c rfl inp0 st0 live inj
    (eta p) hη η1 near ef hf
  have z:=post 0
  rw [db,cm] at spec
  rw [db] at ret
  simp only [cm,db] at z
  refine ⟨t,u,b,f,eb,hb,ef,hf,ct,by simpa using ct',?_,ord,query,front,spans,bx,bw,bend,factors,wx,xw,spec,frob,rank,ret,z.1,z.2.2.2.1,?_⟩
  · intro i hi
    exact (pref i hi).trans (congrFun cm i)
  · intro E
    have ne:=(post E).2.2.2.2.2
    simpa only [db] using ne

end NLARootIndividualReference
end
