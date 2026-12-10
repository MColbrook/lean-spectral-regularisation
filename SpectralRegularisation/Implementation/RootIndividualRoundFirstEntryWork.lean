module

public import SpectralRegularisation.Implementation.RootFirstIndividualRoundLedgerWork
public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork
public import SpectralRegularisation.Implementation.RootTracedReselectionWork
public import SpectralRegularisation.Implementation.RootReselectFinalArraysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

def firstRoundEntry {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  keepRoundControls (NLARootSelectorParameters.guarded (installedProgram sch be))

theorem first_round_entry {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A : CMatrix p.n} {sel dir : MachineState} {δ : ℝ} {seed : Program} {dt : ℕ}
    (origin : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt)
    (flag : sel.indices 120190=1) (bound : ‖A‖≤1) :
    ∃ (t : ℕ) (s : MachineState), execute (firstRoundEntry sch be) t {dir with pc:=0}=some s ∧
      Halted (firstRoundEntry sch be) s ∧ StoredRound p A (NLARootFirstIndividualPencil.B p.n dir) 1 s ∧
      RoundControls p s ∧ (t:ℝ)≤referenceCost q R be C p.n p.L (dir.indices 31)+62+(18*p.n*p.n:ℕ) := by
  have allow:=(origin.high_indices 114004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))).trans
    origin.first_selection.allowed_bad
  rw [origin.first_selection.m_value] at allow
  have controls : RoundControls p dir := by
    refine ⟨origin.parameter_words.2.2.2.1.symm,origin.parameter_words.2.2.2.2.symm,
      (origin.reals.2 90000 (by decide) (by decide) (by decide)).trans
        (origin.first_selection.saved_delta.trans origin.first_selection.parameter_delta.symm),
      (origin.reals.2 114000 (by decide) (by decide) (by decide)).trans origin.first_selection.selector_radius,
      (origin.reals.2 114001 (by decide) (by decide) (by decide)).trans origin.first_selection.threshold,?_⟩
    rw [origin.first_selection.parameter_depth]; exact allow
  obtain ⟨u,v,b,r,f,z,eb,hb,ef,hf,cu,_,post,_⟩:=reselect_individual_traced sch hq be adopt origin flag bound
  have norms:=guarded_first_individual_basis sch hq be adopt origin flag bound eb hb
  have frame:=(reselect_final sch be post eb hb ef hf).1
  have h:=first_observed_round origin flag post bound norms frame
  have stored : StoredRound p A (NLARootFirstIndividualPencil.B p.n dir) 1 b :=
    ⟨h.seed,h.ledger,⟨_,_,post.installed.1⟩,h.live,h.normalized⟩
  obtain ⟨s,es,hs,ctl,mem,ix⟩:=keep_round_controls _ dir b u controls eb hb
  refine ⟨u+22,s,es,hs,stored_round_frame stored mem ix,ctl,?_⟩
  push_cast at cu ⊢
  linarith only [cu]

end NLARootIndividualReference
end
