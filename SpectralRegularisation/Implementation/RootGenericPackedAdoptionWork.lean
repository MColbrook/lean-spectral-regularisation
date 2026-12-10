module

public import SpectralRegularisation.Implementation.RootIndividualPhaseBasisWindowWork
public import SpectralRegularisation.Implementation.RootIndividualMaterializedLiveWork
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
open scoped BigOperators Matrix.Norms.L2Operator

open NLARootTerminalContinuation NLABalancedRecoveryStageSequence

def packedAdoptionSuffix {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram NLARootAdoptionRoot.rootProgram
    (sequenceProgram (NLANaturalIndexCode.program candidateSet) (advanceProgram sch 127205 111013))

attribute [local irreducible] NLARootAdoptionRoot.rootProgram advanceProgram
theorem packed_adoption_suffix {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ} (ready : FastRetainedAdoption sch C)
    (a : MachineState) (p : Parameters) (D : SourceData p.n 1 1)
    (geo : Geometry a) (hn : order a=p.n) (hL : a.indices 91010=p.L) (oh : D.H=H p)
    (mat : HEq (currentMatrix a) D.B) (loc : Located D a) (old : Function.Injective D.eigenvals)
    (tr : a.indices 127205+2*p.n*p.n≤a.indices 31) (pr : a.indices 111013+2*p.n*p.n≤a.indices 31)
    (tb : rawMatrix a.memory (a.indices 127205) p.n p.n=D.B) :
    ∃ (t u : ℕ) (f : MachineState),
      execute (packedAdoptionSuffix sch) (t+1+(10+1+u)) {a with pc:=0}=some f ∧ Halted (packedAdoptionSuffix sch) f ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {a with pc:=0} ∧ (u:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧
      Materialized p D.B (rawMatrix a.memory (a.indices 111013) p.n p.n) f ∧ StoredSpans p.n f.indices ∧ InstalledNorms p f := by
  obtain ⟨t,u,b,f,eb,hb,ef,hf,ct,cu,m,live⟩:=materialized_matched_live sch ready a p D geo hn hL oh mat loc old tr pr tb
  obtain ⟨t',u',b',f',eb',hb',ef',hf',cols,winv⟩:=materialized_matched_basis sch hq ready a p D geo hn hL oh mat loc old tr pr tb
  have beq:=(execute_halted_trace_unique _ _ _ _ _ _ eb eb' hb hb').2
  subst b'
  have feq:=(execute_halted_trace_unique _ _ _ _ _ _ ef ef' hf hf').2
  subst f'
  obtain ⟨ec,hc,_⟩:=candidate_exec b
  have inner:=execute_sequence _ _ _ _ _ _ _ ec hc ef
  have stop:=halted_sequence (NLANaturalIndexCode.program candidateSet) (advanceProgram sch 127205 111013) f hf
  have whole:=execute_sequence _ _ _ _ _ _ _ eb hb inner
  let last:=relocateState NLARootAdoptionRoot.rootProgram.length (relocateState (NLANaturalIndexCode.program candidateSet).length f)
  have fns : InstalledNorms p f:=⟨cols,winv⟩
  have fm : Materialized p D.B (rawMatrix a.memory (a.indices 111013) p.n p.n) last:=materialized_pc m _
  have final : InstalledNorms p last:=individual_materialized_norms_pc fns _
  exact ⟨t,u,last,whole,halted_sequence _ _ _ stop,ct,cu,fm,live,final⟩
end NLARootIndividualReference
end
