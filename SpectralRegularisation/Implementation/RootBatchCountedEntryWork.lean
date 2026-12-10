module

public import SpectralRegularisation.Implementation.RootBatchCountProgramWork
public import SpectralRegularisation.Implementation.RootBatchEntryStatsWork
public import SpectralRegularisation.Implementation.RootBatchLiteralEntryWork

@[expose] public section

/-! The full literal flag-two execution produces the new bad-label count,
strict threshold and score words, including its early-exit decision. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
  NLARootInitialReferenceController NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

def countedBody {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := sequenceProgram (entryStatsBody sch) countProgram
def countedEntry {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) := batchGate (countedBody sch)

def Counted {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (A : CMatrix n) (delta : ℝ) (p : Parameters)
    (sel f : MachineState) (ticks : ℕ) : Prop :=
  ∃ (t u v w a b : ℕ) (starter roots vectors stats norm : MachineState) (D : SourceData n 1 1),
    ticks=4+(t+1+u+1+(v+1+w)+1+(a+1+b)) ∧
    t≤(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2 ∧
    (u:ℝ)≤NLARootAdoptionRoot.timeBudget {starter with pc:=0} ∧
    v≤NLALocalIterationCandidateProgram.clock q R n 1 1 (roots.indices 17) (roots.indices 96081) (roots.indices 31)+26 ∧
    w≤NLALocalIterationCandidateStatisticsProgram.clock n ∧ a≤15*n+17 ∧ b≤200*(n+1)^2 ∧
    SourceWords n roots D ∧ D.H=H p ∧ ‖D.B-A‖<delta/3 ∧
    8*NLARootOldPoleReferenceDistance.paperG0 n delta≤‖D.B.charpoly.discr‖ ∧
    (∀ i,i<sel.indices 31→ roots.memory i=sel.memory i) ∧
    (∀ i,i<roots.indices 31→ stats.memory i=roots.memory i) ∧
    (∀ i,i<stats.indices 31→ f.memory i=stats.memory i) ∧
    NLALocalIterationCandidateStatisticsData.Result {vectors with pc:=0} stats ∧
    NLALocalIterationCandidateData.Result sch n 1 1 (roots.indices 15) (roots.indices 17) (roots.indices 16)
      (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20) (roots.indices 31)
      {NLARootInitialCandidateMarshal.published {roots with pc:=0} with pc:=0} vectors ∧
    Normalize.Ready {stats with pc:=0} norm ∧ NLAIndividualReferenceSelectorFrontRoot.Result {norm with pc:=0} f ∧
    let z:=rootQuery n roots
    let pick:=rankOnePick D z
    Current D z pick stats ∧ Function.Injective z ∧ (∀ i j,z i≠D.eigenvals j) ∧
    (∀ i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*n)) ∧
    f.indices 107700=paperM n 0 ∧ f.indices 114013=(markedLabels (candidateRatio D z pick) (M p)).length ∧
    f.registers 114001=4*M p ∧
    (∀ i : Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=
      ((candidateRatio D z pick i^2:ℝ):ℂ) ∧ trueRatio D i/4≤candidateRatio D z pick i ∧
        candidateRatio D z pick i≤4*trueRatio D i) ∧
    (f.indices 107700 < f.indices 114013 →
      let out:=(markedLabels (candidateRatio D z pick) (M p)).take (paperM n 0)
      out.length=paperM n 0 ∧ out.Nodup ∧ ∀ i,i∈out→4*M p<candidateRatio D z pick i)

theorem entry_counted {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {A : CMatrix n} {delta : ℝ} {p : Parameters} {seed : Program} {sel : MachineState}
    (hs : NLARootLiteralFirstSelection.Result n A delta seed p sel) (ha : ‖A‖≤1) (flag : sel.indices 120190=2) :
    ∃ ticks f,execute (countedEntry sch) ticks {sel with pc:=0}=some f ∧ Halted (countedEntry sch) f ∧
      Counted sch A delta p sel f ticks ∧
      ∃ bodyTicks inner,ticks=4+bodyTicks ∧ execute (countedBody sch) bodyTicks (gateState sel 0)=some inner ∧
        Halted (countedBody sch) inner ∧ f=relocateState 4 inner := by
  obtain ⟨t,u,v,w,starter,roots,vec,stats,D,_,_,tm,um,vm,wm,word,hh,err,disc,span,sm,rm,nd,rad,ml,qptr,
    raw,stored,⟨body,eh,hb,eqBody⟩,fine,inj,away,ws⟩:=entry_stats sch hq hs ha flag
  let pick:=rankOnePick D (rootQuery n roots)
  have cur:=current_data sch D roots vec stats span sm nd qptr raw stored
    (fun i=>⟨(ws i).1,(ws i).2.1,(ws i).2.2.1,(ws i).2.2.2.1⟩)
  have cur0 : Current D (rootQuery n roots) pick {stats with pc:=0}:={cur with}
  obtain ⟨a,b,norm,last,ec,hc,ta,tb,normalized,full,count,sc,pre,threshold,mEnd⟩:=
    count_current p {stats with pc:=0} rfl cur0 inj hs.parameter_n rad
  have ec' : execute countProgram (a+1+b) {body with pc:=0}=some last:=by simpa only [eqBody,relocateState] using ec
  have run:=execute_sequence (entryStatsBody sch) countProgram (gateState sel 0) body last
    (t+1+u+1+(v+1+w)) (a+1+b) eh hb ec'
  have ht:=halted_sequence (entryStatsBody sch) countProgram last hc
  obtain ⟨r,h⟩:=batch_gate_exec flag run ht
  let f:=relocateState 4 (relocateState (entryStatsBody sch).length last)
  have mVal : f.indices 107700=paperM n 0:=mEnd.trans ml
  refine ⟨_,f,r,h,?_,⟨_,_,rfl,run,ht,rfl⟩⟩
  refine ⟨t,u,v,w,a,b,starter,roots,vec,stats,norm,D,rfl,tm,um,vm,wm,ta,tb,word,hh,err,disc,rm,sm,pre,
    raw,stored,normalized,⟨{full.cache with},full.frontier⟩,cur,inj,away,fine,mVal,count,threshold,fun i=>⟨sc i,(ws i).2.2.2.2⟩,?_⟩
  intro cont
  exact marked_prefix _ _ _ (by change last.indices 107700<last.indices 114013 at cont;rw [mEnd,ml,count] at cont;exact cont.le)

end NLARootBatch
end
