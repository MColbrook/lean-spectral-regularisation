module

public import SpectralRegularisation.Implementation.RootBatchEntryTraceWork
public import SpectralRegularisation.Implementation.RootBatchFirstScoreWordsWork

@[expose] public section

/-! A flag-two branch with one charged run from selection through the
old-pole perturbation, matched roots, cofactor vectors and physical
norm/pairing tables. The same candidate and matched-label ordering
support every reported value. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLARootInitialReferenceController NLABalancedRecoveryStageSequence NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def entryStatsBody {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := sequenceProgram (entryRootBody sch) (scoreWordsProgram sch)
def entryStatsProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := batchGate (entryStatsBody sch)

theorem entry_stats {n q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {seed : Program} {p : Parameters} {sel : MachineState}
    (hs : NLARootLiteralFirstSelection.Result n A delta seed p sel) (hA : ‖A‖≤1) (flag : sel.indices 120190=2) :
    ∃ (t u v w : ℕ) (starter roots vectors f : MachineState) (D : SourceData n 1 1),
      execute (entryStatsProgram sch) (4+(t+1+u+1+(v+1+w))) {sel with pc:=0}=some f ∧ Halted (entryStatsProgram sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2 ∧
      (u:ℝ)≤NLARootAdoptionRoot.timeBudget {starter with pc:=0} ∧
      v≤NLALocalIterationCandidateProgram.clock q R n 1 1 (roots.indices 17) (roots.indices 96081) (roots.indices 31)+26 ∧
      w≤NLALocalIterationCandidateStatisticsProgram.clock n ∧
      SourceWords n roots D ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 ∧
      8*NLARootOldPoleReferenceDistance.paperG0 n delta≤‖D.B.charpoly.discr‖ ∧
      NLARootLiteralInitialRoots.Spans n roots ∧
      (∀ i,i<roots.indices 31→ f.memory i=roots.memory i) ∧
      (∀ i,i<sel.indices 31→ roots.memory i=sel.memory i) ∧
      f.indices 0=n ∧ f.registers 106180=p.radius ∧ f.indices 107700=paperM n 0 ∧
      f.indices 113707=roots.indices 96081 ∧
      NLALocalIterationCandidateStatisticsData.Result {vectors with pc:=0} f ∧
      NLALocalIterationCandidateData.Result sch n 1 1 (roots.indices 15) (roots.indices 17) (roots.indices 16)
        (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20) (roots.indices 31)
        {NLARootInitialCandidateMarshal.published {roots with pc:=0} with pc:=0} vectors ∧
      (∃ body,execute (entryStatsBody sch) (t+1+u+1+(v+1+w)) (gateState sel 0)=some body ∧
        Halted (entryStatsBody sch) body ∧ f=relocateState 4 body) ∧
      let z:=rootQuery n roots
      (∀ i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*n)) ∧ Function.Injective z ∧ (∀ i j,z i≠D.eigenvals j) ∧
      ∀ i : Fin n,
        NLAPolynomialDegree.readComplex f.memory (f.indices 15) i.val=((‖sourceRight D (z i) 0‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 16) i.val=((‖sourceLeft D (z i) 0‖^2 : ℝ):ℂ) ∧
        NLAPolynomialDegree.readComplex f.memory (f.indices 17) i.val=sourcePairing D (z i) 0 0 ∧
        sourcePairing D (z i) 0 0≠0 ∧ trueRatio D i/4≤candidateRatio D z (rankOnePick D z) i ∧
          candidateRatio D z (rankOnePick D z) i≤4*trueRatio D i := by
  obtain ⟨t,u,start,roots,D,_,_,tb,ub,_,words,dh,err,disc,dim,_,span,rmem,rad,ml,old,
    ⟨body,eb,hb,rootBody⟩,fine,acc,inj,away⟩:=entry_roots_trace sch hq hs hA flag
  obtain ⟨v,w,vec,sc,es,he,vb,wb,stat,raw,pre,nf,data⟩:=
    first_score_words sch hq {roots with pc:=0} rfl dim span D words old acc inj away
  have es' : execute (scoreWordsProgram sch) (v+1+w) {body with pc:=0}=some sc:=by
    simpa only [rootBody,relocateState] using es
  have run:=execute_sequence (entryRootBody sch) (scoreWordsProgram sch) (gateState sel 0) body sc
    (t+1+u) (v+1+w) eb hb es'
  let fin:=relocateState (entryRootBody sch).length sc
  have hh:=halted_sequence (entryRootBody sch) (scoreWordsProgram sch) sc he
  obtain ⟨ex,ht⟩:=batch_gate_exec flag run hh
  refine ⟨t,u,v,w,start,roots,vec,relocateState 4 fin,D,ex,ht,tb,ub,vb,wb,words,dh,err,disc,span,
    pre,rmem,nf,?_,?_,?_,{stat with},raw,⟨fin,run,hh,rfl⟩,fine,inj,away,data⟩
  · exact (stat.registers 106180 (by decide)).trans ((raw.reals 106180 (by decide)).trans
      ((congrFun (NLARootInitialCandidateMarshal.published_reals {roots with pc:=0}) 106180).trans rad))
  · exact (stat.indices 107700 (by decide) (by decide) (by decide)).trans
      ((raw.indices 107700 (by decide) (by decide)).trans
        ((NLARootInitialCandidateMarshal.published_index_frame {roots with pc:=0} 107700 (by decide) (by decide)).trans ml))
  · exact (stat.indices 113707 (by decide) (by decide) (by decide)).trans raw.cached.z_eq

end NLARootBatch
end
