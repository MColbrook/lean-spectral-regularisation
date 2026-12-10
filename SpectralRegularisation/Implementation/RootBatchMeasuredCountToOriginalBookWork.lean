module

public import SpectralRegularisation.Implementation.RootBatchActualCountSelectsCofactorSourcesWork
public import SpectralRegularisation.Implementation.RootBatchPreparedOriginalCofactorBookWork
public import SpectralRegularisation.Implementation.RootBatchCofactorBookFrameWork
public import SpectralRegularisation.Implementation.RootBatchCompleteBookDirectoryFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors NLARootGeneralCandidate NLABalancedRecoveryStageSequence NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
def countedOriginalCofactorBook:=sequenceProgram momentCountAndLabels prepareMarkedCofactorBook
theorem measured_count_to_original_book {p:Parameters} {r s m:ℕ} {D:SourceData p.n r s} {z:Fin p.n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (inj:Function.Injective z) (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L)
    (a:MachineState) (pc:a.pc=0) (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick m a) (raw:AbsoluteAdjugateSources D z pick a):
    let M:=(2:ℝ)^20*(p.n:ℝ)/a.registers 106180
    ∃ t f score,execute countedWithTargetNorms t a=some f ∧ Halted countedWithTargetNorms f ∧ TargetCountWords D z pick m a f score ∧
      (f.indices 107700≤f.indices 114013 → ∃ (T:ℕ) (g:MachineState) (ids:Fin (a.indices 107700)→Fin p.n),
        execute countedOriginalCofactorBook T a=some g ∧ Halted countedOriginalCofactorBook g ∧
        T≤2000*(p.n+1)*(m+1)^2+32*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+57*a.indices 107700+
          a.indices 107700*(11600*p.L+95*(r+s))+120 ∧
        StoredCofactorBook D z pick ids g ∧ Function.Injective ids ∧
        (∀ j,4*M<score (ids j) ∧ NLAPolynomialDegree.readComplex g.memory (g.indices 177010) j.val=z (ids j)) ∧
        a.indices 31≤g.indices 177011 ∧ g.indices 177010+2*a.indices 107700≤g.indices 177011 ∧ g.indices 177011+2≤g.indices 31 ∧
        g.indices 177018+2*(a.indices 107700*r)≤g.indices 177011 ∧ g.indices 177019+2*(a.indices 107700*s)≤g.indices 177011 ∧
        g.indices 177003=p.n ∧ (∀ x,x<a.indices 31 → g.memory x=a.memory x) ∧
        ∀ k,k∈groupAndCachePorts → g.indices k=a.indices k):=by
  intro M
  obtain ⟨t,f,score,test,done,clock,checked⟩:=strict_count_to_cofactor_sources near inj a pc source raw
  refine ⟨t,f,score,test,done,clock,?_⟩
  intro enough
  obtain ⟨u,b,ids,labels,hb,bt,data,distinct,selection,nodeLive,oldFront,level,low⟩:=checked enough
  let c:={b with pc:=0}
  have copy:MarkedCofactorSources D z pick ids c:=⟨data.dimension,data.count,data.rightWidth,data.leftWidth,data.rawR,data.rawL,
    data.R,data.L,data.normLive,data.measured,data.labelsLive,data.labels⟩
  obtain ⟨v,g,run,hg,price,book,span,preserved⟩:=physically_prepare_marked_cofactors ids near H c rfl (level.trans lev) copy
  let out:=relocateState momentCountAndLabels.length g
  have result:StoredCofactorBook D z pick ids out:=book.transport rfl rfl (fun _ _=>rfl)
  have nodes (i:Fin (a.indices 107700)):NLAPolynomialDegree.readComplex out.memory (out.indices 177010) i.val=z (ids i):=by
    change NLAPolynomialDegree.readComplex g.memory (g.indices 177010) i.val=_
    rw [span.nodes];apply Eq.trans _ (selection i).2
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ preserved
    have il:=i.isLt;change b.indices 130858+2*i.val+1<b.indices 31;omega
  refine ⟨_,out,ids,execute_sequence _ _ _ _ _ _ _ labels hb run,halted_sequence _ _ _ hg,by omega,result,distinct,
    fun i=>⟨(selection i).1,nodes i⟩,oldFront.trans span.first,?_,span.scratch,span.right,span.left,span.dim,?_,?_⟩
  · change g.indices 177010+2*a.indices 107700≤g.indices 177011
    rw [span.nodes];exact nodeLive.trans span.first
  · intro x hx;exact (preserved x (hx.trans_le oldFront)).trans (low x hx)
  · intro k hk;exact (marked_book_keeps_source_directories run k hk).trans (count_and_label_static_directories labels k hk)
end NLARootBatch.Gather
end
