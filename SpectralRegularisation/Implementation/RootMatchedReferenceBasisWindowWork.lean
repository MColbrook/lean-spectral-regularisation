module

public import SpectralRegularisation.Implementation.RootAdvanceBasisWindowWork
public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork
public import SpectralRegularisation.Implementation.RootPhysicalReentrySpansWork

@[expose] public section

/-! The matched root solver and corrected eigensystem leave all five reference arrays
inside the final allocation frontier, ready for the next physical selector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAIndividualMatrixVector NLARootGeneralGenerator NLARootGeneralCandidate NLARootIndividualCoordinateCall
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLARootGeneralInverse
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAResolventTrueVectors
  NLAFFTClientStoredCandidatePrefix NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAFFTClientBatchedCoreArbitraryLogScale NLALocalIterationImplicitReference NLARootReferenceContinuation
  NLAFFTClientStoredCandidateMatrixPrefix
open NLAMatrixVectorNormBridge
open scoped BigOperators Matrix.Norms.L2Operator

theorem materialized_matched_basis {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ} (ready : FastRetainedAdoption sch C)
    (a : MachineState) (p : Parameters) (D : SourceData p.n 1 1)
    (geo : Geometry a) (hn : order a=p.n) (hL : a.indices 91010=p.L) (oh : D.H=H p)
    (mat : HEq (currentMatrix a) D.B) (loc : Located D a) (old : Function.Injective D.eigenvals)
    (tr : a.indices 127205+2*p.n*p.n≤a.indices 31) (pr : a.indices 111013+2*p.n*p.n≤a.indices 31)
    (tb : rawMatrix a.memory (a.indices 127205) p.n p.n=D.B) :
    ∃ (t u : ℕ) (b f : MachineState),
      execute NLARootAdoptionRoot.rootProgram t {a with pc:=0}=some b ∧ Halted NLARootAdoptionRoot.rootProgram b ∧
      execute (advanceProgram sch 127205 111013) u {(candidateReady b) with pc:=0}=some f ∧ Halted (advanceProgram sch 127205 111013) f ∧
      (∀ j : Fin p.n,(8/9:ℝ)≤‖columnMatrix (physicalX p.n f) j‖ ∧ ‖columnMatrix (physicalX p.n f) j‖≤1) ∧
      ‖physicalW p.n f‖≤2*(H p)^(32*p.n) := by
  obtain ⟨t,b,D',eb,hb,ct,hr,_,db,dx,dw,dl,dq,df,ds,dh,_,_,fine⟩:=matched_source_at_dimension
    a p D geo hn rfl hL oh mat
  have loc' : Located D' a:={loc with stored:=
    ⟨loc.stored.nodes.trans dl.symm,loc.stored.q.trans dq.symm,loc.stored.f.trans df.symm,
      loc.stored.leftFactor.trans ds.symm,loc.stored.x.trans dx.symm,loc.stored.w.trans dw.symm⟩}
  obtain ⟨inp,stored,live⟩:=located_data hn hr loc'
  let c:=candidateReady b
  have cm : c.memory=b.memory:=(candidate_exec b).2.2
  have old' : Function.Injective D'.eigenvals:=dl ▸ old
  have hη:= (eta_positive p).le
  have η1:=NLARootAdoptionGeometryBridge.eta_le_one p
  have near (i : Fin p.n) : ‖vectorWords p.n c.memory (b.indices 96081) i-D'.μ i‖≤eta p*D'.H⁻¹^(100*p.n):=by
    rw [cm];exact fine i
  obtain ⟨tSpan,pSpan,trial,proxy⟩:=root_update hr tr pr
  obtain ⟨u,f,ef,hf,cols,inv⟩:=advance_basis_window sch hq ready D' c 127205 111013 (by decide) (by decide)
    inp stored live old' (eta p) hη η1 near (trial.trans (tb.trans db.symm)) tSpan pSpan
  rw [dh,oh] at inv
  exact ⟨t,u,b,f,eb,hb,ef,hf,cols,inv⟩
end NLARootIndividualReference
end
