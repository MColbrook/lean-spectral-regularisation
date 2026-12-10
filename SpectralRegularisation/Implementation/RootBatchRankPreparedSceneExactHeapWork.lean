module

public import SpectralRegularisation.Implementation.RootBatchSelectedScenesAfterSharedMeasurementWork
public import SpectralRegularisation.Implementation.RootBatchRankPreparedBookExactHeapWork
public import SpectralRegularisation.Implementation.RootBatchRankPreparedPanelFrontierWork
public import SpectralRegularisation.Implementation.RootBatchSelectedBookFromSharedCountWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredWordsToSelectedScenesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors NLARootGeneralCandidate NLABalancedRecoveryStageSequence NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
def measuredPanelTop (counted n m r l:ℕ):ℕ:=counted+4*n+6*m+2*(m*r)+2*(m*l)+2+rightBase n m+2*n*m
theorem selected_scene_frontier {p:Parameters} {r s m:ℕ} {D:SourceData p.n r s} {z:Fin p.n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L)
    (a f:MachineState)(score:Fin p.n→ℝ) (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick m a) (raw:AbsoluteAdjugateSources D z pick a)
    (count:TargetCountWords D z pick m a f score)(enough:f.indices 107700≤f.indices 114013)
    (kept:∀k∈([91010,113711,113712,181210,181211]:List ℕ),f.indices k=a.indices k)
    (cache:∀k∈groupAndCachePorts,f.indices k=a.indices k):
    let M:=(2:ℝ)^20*(p.n:ℝ)/a.registers 106180
∃ (T:ℕ) (g:MachineState) (ids:Fin (a.indices 107700)→Fin p.n),
        execute postCountScenes T {f with pc:=0}=some g ∧ Halted postCountScenes g ∧
        g.indices 177027=measuredPanelTop (f.indices 31) p.n (a.indices 107700) r s ∧
        T≤17*p.n+57*a.indices 107700+
          a.indices 107700*(11600*p.L+95*(r+s))+150 ∧
        SelectedPanelStartup D z pick ids a g ∧ Function.Injective ids ∧ ∀ j,4*M<score (ids j):=by
  intro M
  obtain ⟨u,b,ids,labels,hb,bookFront,bt,data,distinct,selection,oldFront,nodes,temp,right,left,dim,low,dirs⟩:=computed_book_frontier near H a f score lev source raw count enough kept cache
  let c:={b with pc:=0}
  have copy:StoredCofactorBook D z pick ids c:=data.transport rfl rfl (fun _ _=>rfl)
  obtain ⟨g,stage,hg,top,scene⟩:=configured_panel_frontier (orig:=a) (a:=c) rfl copy dim low oldFront temp nodes (fun i=>(selection i).2) left right dirs
  let out:=relocateState postCountBook.length g
  have carry:SelectedPanelStartup D z pick ids a out:=⟨scene.book.transport rfl rfl (fun _ _=>rfl),scene.dim,scene.old,scene.src,scene.safe,scene.room,
    scene.queries,scene.node,scene.dir,scene.count,scene.cap,scene.leftOffset,scene.rightOffset,scene.leftPanel,scene.rightPanel,scene.ordinal,
    scene.one,scene.source,scene.order,scene.before⟩
  exact ⟨_,out,ids,execute_sequence _ _ _ _ _ _ _ labels hb stage,halted_sequence _ _ _ hg,by change g.indices 177027=_; change g.indices 177027=b.indices 31+_+_ at top;rw [top,bookFront];rfl,by omega,carry,distinct,fun i=>(selection i).1⟩
end NLARootBatch.Gather
end
