module

public import SpectralRegularisation.Implementation.RootIndividualPreserveTrialProxyWork
public import SpectralRegularisation.Implementation.RootGeneralPhysicalReentryWork
public import SpectralRegularisation.Implementation.RootIndividualMatchedCorrectionWork

@[expose] public section

/-! The two old arrays are read from the incoming packed state. Matched roots
are calculated by the solver before the corrected matrix is materialized. -/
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
open scoped BigOperators Matrix.Norms.L2Operator

def physicalB (n : ℕ) (s : MachineState) := rawMatrix s.memory (s.indices 120001) n n
def physicalE (n : ℕ) (s : MachineState) := rawMatrix s.memory (s.indices 118000) n n
def physicalX (n : ℕ) (s : MachineState) := rawMatrix s.memory (s.indices 120002) n n
def physicalW (n : ℕ) (s : MachineState) := rawMatrix s.memory (s.indices 120003) n n
def physicalValues (n : ℕ) (s : MachineState) := vectorWords n s.memory (s.indices 120004)

structure Materialized (p : Parameters) (trial proxy : CMatrix p.n) (f : MachineState) : Prop where
  dimension : f.indices 0=p.n
  frontier : f.indices 120001+2*p.n*p.n=f.indices 31
  error : physicalE p.n f=proxy
  left_inverse : physicalW p.n f*physicalX p.n f=1
  right_inverse : physicalX p.n f*physicalW p.n f=1
  diagonalization : physicalB p.n f=physicalX p.n f*diagonal (physicalValues p.n f)*physicalW p.n f
  injective : Function.Injective (physicalValues p.n f)
  simple : (physicalB p.n f).charpoly.Separable
  rank : (physicalB p.n f-trial).rank≤1
  small : frob (physicalB p.n f-trial)≤eta p
  retention : (9/10:ℝ)*‖trial.charpoly.discr‖≤‖(physicalB p.n f).charpoly.discr‖

theorem materialized_matched {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ} (ready : FastRetainedAdoption sch C)
    (a : MachineState) (p : Parameters) (D : SourceData p.n 1 1)
    (geo : Geometry a) (hn : order a=p.n) (hL : a.indices 91010=p.L) (oh : D.H=H p)
    (mat : HEq (currentMatrix a) D.B) (loc : Located D a) (old : Function.Injective D.eigenvals)
    (tr : a.indices 127205+2*p.n*p.n≤a.indices 31) (pr : a.indices 111013+2*p.n*p.n≤a.indices 31)
    (tb : rawMatrix a.memory (a.indices 127205) p.n p.n=D.B) :
    ∃ (t u : ℕ) (b f : MachineState),
      execute NLARootAdoptionRoot.rootProgram t {a with pc:=0}=some b ∧ Halted NLARootAdoptionRoot.rootProgram b ∧
      execute (advanceProgram sch 127205 111013) u {(candidateReady b) with pc:=0}=some f ∧ Halted (advanceProgram sch 127205 111013) f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {a with pc:=0} ∧ (u:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧
      Materialized p D.B (rawMatrix a.memory (a.indices 111013) p.n p.n) f := by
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
  obtain ⟨u,f,ef,hf,cu,pre,dim,fr,qptr,pe,wx,xw,diag,rank,tiny,ret⟩:=advance sch ready D' c 127205 111013
    (by decide) (by decide) inp stored live old' (eta p) hη η1 near (trial.trans (tb.trans db.symm)) tSpan pSpan
  have inj := (matched_next_reference D' _ _ η1 near).1
  have eqn : physicalValues p.n f=vectorWords p.n c.memory (b.indices 96081) := by
    unfold physicalValues
    rw [qptr];exact nodeVector_prefix _ _ _ _ _ pre live.query
  have injf : Function.Injective (physicalValues p.n f):=eqn ▸ inj
  have simple:=(charpoly_separable_iff_injective _ _ _ _ wx diag).mpr injf
  rw [db] at rank tiny ret
  refine ⟨t,u,b,f,eb,hb,ef,hf,ct,by simpa using cu,?_⟩
  exact ⟨dim,fr,pe.trans proxy,wx,xw,diag,injf,simple,rank,tiny,ret⟩

end NLARootIndividualReference
end
