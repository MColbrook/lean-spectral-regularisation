module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedBodyWork
public import SpectralRegularisation.Implementation.RootIndividualLookaheadEnergyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence

attribute [local irreducible] stateEnergy individualRoundProgram roundLookahead compact

theorem compacted_individual_body_gain {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j t : ℕ} {s f : MachineState}
    (acc : accelerated p) (h : IndividualCheckpoint p A base j s) (one : s.indices 114016=1)
    (run : execute (compactedIndividualBody sch be) t (NLARootIndividualLoop.ready s)=some f)
    (halt : Halted (compactedIndividualBody sch be) f) :
    stateEnergy p s+(p.n:ℝ)/100≤stateEnergy p f := by
  let input:=NLARootIndividualLoop.ready s
  have cp : IndividualCheckpoint p A base j input:=checkpoint_registers h 0 1
  obtain ⟨v,r,scan,ev,hv,_,obs⟩:=scan_stored_round cp.stored cp.controls
  have flag : scan.indices 114016=1 := (checkpoint_flag cp obs).symm.trans one
  obtain ⟨k,a,ea,ha,hs,cs,_,gain⟩:=individual_step_energy sch hq be adopt acc obs flag cp.controls ev hv
  obtain ⟨u,b,eb,hb,cb⟩:=create_individual_checkpoint hs cs
  have energy:=lookahead_preserves_energy hs cs eb hb
  obtain ⟨c,last,ec,hc,_,_,_,_,kept⟩:=compact_individual_checkpoint cb
  have body:=execute_sequence _ _ _ _ _ _ _ ea ha eb
  have bh:=halted_sequence (individualRoundProgram sch be) roundLookahead b hb
  have whole:=execute_sequence _ _ _ _ _ _ _ body bh ec
  have wh:=halted_sequence (individualBody sch be) compact last hc
  have tied:=(execute_halted_trace_unique _ _ _ _ _ _ run whole halt wh).2
  rw [tied]
  have pcEnergy (offset : ℕ) (a : MachineState) :
      stateEnergy p (relocateState offset a)=stateEnergy p a:=by
    unfold stateEnergy
    rfl
  rw [pcEnergy,kept,energy]
  have inputEnergy : stateEnergy p input=stateEnergy p s:=by
    unfold stateEnergy
    rfl
  rw [inputEnergy] at gain
  exact gain

end NLARootIndividualReference
end
