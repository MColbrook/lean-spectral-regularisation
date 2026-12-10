module

public import SpectralRegularisation.Implementation.RootTracedSelectorFrontierWork
public import SpectralRegularisation.Implementation.RootAssemblyRescanSavedReferenceWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentStarterExecutionWork
public import SpectralRegularisation.Implementation.RootIndividualRoundDecisionCongruenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLARootReferenceContinuation
  NLARootRecurrentSelector NLARootTerminalContinuation NLABalancedRecoveryStageSequence

theorem rescan_after_source_with_arena {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s prior raw a:MachineState}
    (obs:RoundObservation p A base j s prior raw) (ctl:RoundControls p a)
    (dim:a.indices 0=s.indices 0) (growth:s.indices 31≤a.indices 31)
    (low:∀ x,x<s.indices 31 → a.memory x=s.memory x)
    (ports:∀ k,k∈[120001,120002,120003,120004,118000] → a.indices k=s.indices k):
    ∃ u ready f, execute secondSelector u {a with pc:=0}=some f ∧ Halted secondSelector f ∧
      f.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (a.indices 31)+5*p.n+NLAIndividualReferenceSelector.depth ready ∧ RoundObservation p A base j a ready f ∧ f.indices 114016=raw.indices 114016 ∧
      physicalX p.n a=physicalX p.n s ∧ physicalW p.n a=physicalW p.n s ∧
      physicalValues p.n a=physicalValues p.n s ∧ physicalB p.n a=physicalB p.n s ∧ physicalE p.n a=physicalE p.n s ∧
      u≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)):=by
  have nd:=dim.trans obs.dimension
  have live:StoredSpans p.n a.indices:=by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rw [ports _ (by decide)]
    exacts [obs.live.current.trans growth,obs.live.right.trans growth,obs.live.inverse.trans growth,
      obs.live.nodes.trans growth,obs.live.proxy.trans growth]
  have B:physicalB p.n a=physicalB p.n s:=by
    unfold physicalB;rw [ports _ (by decide)];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ low obs.live.current
  have X:physicalX p.n a=physicalX p.n s:=by
    unfold physicalX;rw [ports _ (by decide)];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ low obs.live.right
  have W:physicalW p.n a=physicalW p.n s:=by
    unfold physicalW;rw [ports _ (by decide)];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ low obs.live.inverse
  have E:physicalE p.n a=physicalE p.n s:=by
    unfold physicalE;rw [ports _ (by decide)];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ low obs.live.proxy
  have V:physicalValues p.n a=physicalValues p.n s:=by
    unfold physicalValues;rw [ports _ (by decide)]
    exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ obs.live.nodes low
  have left:physicalW p.n a*physicalX p.n a=1:=by rw [W,X,obs.left_inverse]
  have inj:Function.Injective (physicalValues p.n a):=V ▸ obs.injective
  obtain ⟨u,r,f,ex,halt,cost,dimR,rm,rr,rt,words,result,_,front,_⟩:=traced_selection_frontier a p.n nd p.order live left
  have after:RoundObservation p A base j a r f:=
    ⟨obs.seed,by rw [B,E];exact obs.ledger,nd,live,⟨fun i=>X ▸ obs.normalized.columns i,W ▸ obs.normalized.inverse⟩,
      left,by rw [X,W,obs.right_inverse],by rw [B,X,W,V,obs.diagonalization],inj,dimR,
      rr.trans ctl.scanRadius,rt.trans ctl.threshold,rm.trans ctl.allowance,intrinsic_score p.order a r dimR inj words,
      result,selector_frame nd p.order live left ex halt⟩
  exact ⟨u,r,f,ex,halt,front,after,(observed_decision_stable after obs X W V).1,X,W,V,B,E,cost⟩
end NLARootBatch.ReferenceStarter
end
