module

public import SpectralRegularisation.Implementation.RootTracedSelectorFrontierWork
public import SpectralRegularisation.Implementation.RootIndividualRoundScanCostWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompactWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLARootTerminalCompact NLARootRecurrentSelector
  NLALocalIterationCandidateStatisticsData

/-- The actual selector applied to a compacted retained reference has both a
uniform clock and a uniformly bounded physical allocation frontier. The
execution and score interpretation reuse observe_round and traced_selection. -/
theorem compacted_round_scan {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (h : StoredRound p A base j b) (ctl : RoundControls p b) (lay : Layout p.n b) :
    ∃ (v : ℕ) (r f : MachineState),execute secondSelector v {b with pc:=0}=some f ∧
      Halted secondSelector f ∧ RoundObservation p A base j b r f ∧
      v≤3000000*(p.n+1)^2*p.L ∧ f.indices 31≤3000*(p.n+1)^2*p.L := by
  obtain ⟨trial,proxy,m⟩:=h.materialized
  obtain ⟨v,r,f,ev,hv,cv,nd,rm,rr,rt,words,result,_,front,raw⟩:=
    traced_selection_frontier b p.n m.dimension p.order h.live m.left_inverse
  have frame:=selector_frame m.dimension p.order h.live m.left_inverse ev hv
  have obs : RoundObservation p A base j b r f :=
    ⟨h.seed,h.ledger,m.dimension,h.live,h.normalized,m.left_inverse,m.right_inverse,
      m.diagonalization,m.injective,nd,rr.trans ctl.scanRadius,rt.trans ctl.threshold,
      rm.trans ctl.allowance,intrinsic_score p.order b r nd m.injective words,result,frame⟩
  have depth:=stored_selector_depth h obs
  have sq : p.n+1≤(p.n+1)^2:=by nlinarith
  have cross : p.n*(p.n+1)≤(p.n+1)^2:=by nlinarith
  have area : (p.n+1)^2≤(p.n+1)^2*p.L:=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((p.n+1)^2) p.level_positive
  have linear:=sq.trans area
  have crossL:=Nat.mul_le_mul_right p.L cross
  have one : 1≤(p.n+1)^2*p.L:=by
    have first : 1≤(p.n+1)^2:=by nlinarith
    exact first.trans area
  have mult:=Nat.mul_le_mul_left (p.n+1) depth
  have clock : v≤3000000*(p.n+1)^2*p.L:=by
    nlinarith only [cv,mult,area,linear,crossL,one]
  have narea : p.n^2≤(p.n+1)^2*p.L:=by
    apply le_trans _ area
    gcongr
    omega
  have nlinear : p.n≤(p.n+1)^2*p.L:=by omega
  have nlevel : p.n*p.L≤(p.n+1)^2*p.L:=by
    exact Nat.mul_le_mul_right p.L (by nlinarith : p.n≤(p.n+1)^2)
  have bounded : f.indices 31≤3000*(p.n+1)^2*p.L:=by
    rw [front,lay.front]
    simp only [finalEnd,pairingBase,betaBase,alphaBase,transposeBase,compactEnd,
      squareWords,vectorWords]
    nlinarith only [depth,narea,nlinear,nlevel,one]
  exact ⟨v,r,f,ev,hv,obs,clock,bounded⟩

end NLARootIndividualReference
end
