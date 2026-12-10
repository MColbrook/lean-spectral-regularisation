module

public import SpectralRegularisation.Implementation.RootBatchSelectedBookFromSharedCountWork
public import SpectralRegularisation.Implementation.RootBatchRankLabelsExactHeapWork
public import SpectralRegularisation.Implementation.RootBatchRankCofactorsExactHeapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors NLARootGeneralCandidate NLABalancedRecoveryStageSequence NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
theorem computed_book_frontier {p:Parameters} {r s m:ℕ} {D:SourceData p.n r s} {z:Fin p.n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L)
    (a f:MachineState)(score:Fin p.n→ℝ) (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick m a) (raw:AbsoluteAdjugateSources D z pick a)
    (count:TargetCountWords D z pick m a f score)(enough:f.indices 107700≤f.indices 114013)
    (kept:∀k∈([91010,113711,113712,181210,181211]:List ℕ),f.indices k=a.indices k)
    (cache:∀k∈groupAndCachePorts,f.indices k=a.indices k):
    let M:=(2:ℝ)^20*(p.n:ℝ)/a.registers 106180
∃ (T:ℕ) (g:MachineState) (ids:Fin (a.indices 107700)→Fin p.n),
        execute postCountBook T {f with pc:=0}=some g ∧ Halted postCountBook g ∧ g.indices 31=f.indices 31+4*p.n+6*a.indices 107700+2*(a.indices 107700*r)+2*(a.indices 107700*s)+2 ∧
        T≤17*p.n+57*a.indices 107700+
          a.indices 107700*(11600*p.L+95*(r+s))+120 ∧
        StoredCofactorBook D z pick ids g ∧ Function.Injective ids ∧
        (∀ j,4*M<score (ids j) ∧ NLAPolynomialDegree.readComplex g.memory (g.indices 177010) j.val=z (ids j)) ∧
        a.indices 31≤g.indices 177011 ∧ g.indices 177010+2*a.indices 107700≤g.indices 177011 ∧ g.indices 177011+2≤g.indices 31 ∧
        g.indices 177018+2*(a.indices 107700*r)≤g.indices 177011 ∧ g.indices 177019+2*(a.indices 107700*s)≤g.indices 177011 ∧
        g.indices 177003=p.n ∧ (∀ x,x<a.indices 31 → g.memory x=a.memory x) ∧
        ∀ k,k∈groupAndCachePorts → g.indices k=a.indices k:=by
  intro M
  obtain ⟨u,b,ids,labels,hb,bt,labelFront,data,distinct,selection,nodeLive,oldFront,level,low⟩:=measured_label_frontier a f score source raw count enough kept
  let c:={b with pc:=0}
  have copy:MarkedCofactorSources D z pick ids c:=⟨data.dimension,data.count,data.rightWidth,data.leftWidth,data.rawR,data.rawL,
    data.R,data.L,data.normLive,data.measured,data.labelsLive,data.labels⟩
  obtain ⟨v,g,run,hg,price,book,span,endAt,preserved⟩:=prepared_cofactors_exact_heap ids near H c rfl (level.trans lev) copy
  let out:=relocateState labelsFromActualCount.length g
  have result:StoredCofactorBook D z pick ids out:=book.transport rfl rfl (fun _ _=>rfl)
  have nodes (i:Fin (a.indices 107700)):NLAPolynomialDegree.readComplex out.memory (out.indices 177010) i.val=z (ids i):=by
    change NLAPolynomialDegree.readComplex g.memory (g.indices 177010) i.val=_
    rw [span.nodes];apply Eq.trans _ (selection i).2
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ preserved
    have il:=i.isLt;change b.indices 130858+2*i.val+1<b.indices 31;omega
  refine ⟨_,out,ids,execute_sequence _ _ _ _ _ _ _ labels hb run,halted_sequence _ _ _ hg,(by change g.indices 31=_;change g.indices 31=b.indices 31+2*p.n+2*_+2*_+2*_+2 at endAt;omega),by omega,result,distinct,
    fun i=>⟨(selection i).1,nodes i⟩,oldFront.trans span.first,?_,span.scratch,span.right,span.left,span.dim,?_,?_⟩
  · change g.indices 177010+2*a.indices 107700≤g.indices 177011
    rw [span.nodes];exact nodeLive.trans span.first
  · intro x hx;exact (preserved x (hx.trans_le oldFront)).trans (low x hx)
  · intro k hk
    have safe:NLARootBatch.MomentConstruction.avoidsIndexSet labelsFromActualCount groupAndCachePorts.contains:=by
      unfold NLARootBatch.MomentConstruction.avoidsIndexSet groupAndCachePorts;decide +kernel
    exact (marked_book_keeps_source_directories run k hk).trans ((NLARootBatch.MomentConstruction.index_set_frame _ _ safe labels (by simpa using hk)).trans (cache _ hk))
end NLARootBatch.Gather
end
