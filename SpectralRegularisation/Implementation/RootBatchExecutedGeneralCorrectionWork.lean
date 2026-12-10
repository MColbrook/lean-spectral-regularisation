module

public import SpectralRegularisation.Implementation.RootBatchPhysicalCorrectionOperandWork
public import SpectralRegularisation.Implementation.RootAdvanceBasisWindowWork
public import SpectralRegularisation.Implementation.RootPhysicalReentrySpansWork
public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork
public import SpectralRegularisation.Implementation.RootTerminalFixedEnergyWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralCandidate NLAResolventTrueVectors NLARootGeneralGenerator
  NLARootReferenceContinuation NLARootLocalStagePotential NLARootIndividualReference NLARootTerminalContinuation
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAFFTClientStoredCandidateMatrixPrefix
  NLAFFTClientCauchyDenseTailData NLARootReferenceSavedPointers
open scoped Matrix.Norms.L2Operator
structure RestartData {p:Parameters}(trial proxy:CMatrix p.n)(rank:ℕ)(f:MachineState):Prop where
  installed:Materialized p (physicalB p.n f) (physicalE p.n f) f
  spans:StoredSpans p.n f.indices
  norms:InstalledNorms p f
  error:physicalE p.n f=proxy
  correctionRank:(physicalB p.n f-trial).rank≤rank
  small:frob (physicalB p.n f-trial)≤eta p
  retention:(9/10:ℝ)*‖trial.charpoly.discr‖≤‖(physicalB p.n f).charpoly.discr‖
theorem install_general_correction {q w r l lambda Q F S z X W cap:ℕ}{p:Parameters}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)(D:SourceData p.n r l)
    (a:MachineState)(inp:NLALocalIterationCandidateData.Inputs p.n r l lambda Q F S z X W cap a)
    (st:Stored D lambda Q F S X W a)(live:Live p.n r l lambda Q F S z X W cap)
    (old:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀ i,‖vectorWords p.n a.memory z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (trial:rawMatrix a.memory (a.indices 139996) p.n p.n=D.B)(bt:a.indices 139996+2*p.n*p.n≤cap)(et:a.indices 139997+2*p.n*p.n≤cap):
    ∃ t f,execute (advanceProgram sch 139996 139997) t {a with pc:=0}=some f ∧ Halted (advanceProgram sch 139996 139997) f ∧
      (t:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      RestartData (p:=p) D.B (rawMatrix a.memory (a.indices 139997) p.n p.n) r f:=by
  have lo:0≤eta p:=(eta_positive p).le
  have hi:=NLARootAdoptionGeometryBridge.eta_le_one p
  obtain ⟨t,f,ef,hf,ct,pre,dim,front,ptr,proxy,wx,xw,diagonalize,rank,tiny,ret⟩:=
    advance sch adopt D a 139996 139997 (by decide) (by decide) inp st live old (eta p) lo hi near trial bt et
  have spans:=advance_spans sch adopt D a 139996 139997 (by decide) (by decide) inp st live old (eta p) lo hi near trial bt et ef hf
  obtain ⟨t',g,eg,hg,cols,inv⟩:=advance_basis_window sch hq adopt D a 139996 139997 (by decide) (by decide) inp st live old (eta p) lo hi near trial bt et
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ef eg hf hg).2
  subst g
  have vals:physicalValues p.n f=vectorWords p.n a.memory z:=by unfold physicalValues;rw [ptr];exact nodeVector_prefix cap z p.n a f pre live.query
  have inj:Function.Injective (physicalValues p.n f):=vals ▸ corrected_labels_injective D _ _ hi near
  have simple:=(charpoly_separable_iff_injective _ _ _ _ wx diagonalize).mpr inj
  have here:Materialized p (physicalB p.n f) (physicalE p.n f) f:=
    ⟨dim,front,rfl,wx,xw,diagonalize,inj,simple,by simp,by simpa only [sub_self,frob_zero] using lo,
      by linarith only [norm_nonneg (physicalB p.n f).charpoly.discr]⟩
  exact ⟨t,f,ef,hf,ct,here,spans,⟨cols,scale ▸ inv⟩,proxy,rank,tiny,ret⟩
end NLARootBatch.Log.Correction
end
