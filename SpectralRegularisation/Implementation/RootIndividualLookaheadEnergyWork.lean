module

public import SpectralRegularisation.Implementation.RootIndividualRoundChargedStepWork
public import SpectralRegularisation.Implementation.RootIndividualRoundLookaheadStoredWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence

theorem lookahead_preserves_energy {p : Parameters} {A base : CMatrix p.n} {j t : ℕ}
    {s f : MachineState} (h : StoredRound p A base j s) (ctl : RoundControls p s)
    (run : execute roundLookahead t {s with pc:=0}=some f) (halt : Halted roundLookahead f) :
    stateEnergy p f=stateEnergy p s := by
  obtain ⟨v,r,scan,ev,hv,_,obs⟩:=scan_stored_round h ctl
  obtain ⟨out,eo,ho,_,mem,_,ix⟩:=lookahead_code ctl ev hv
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ run eo halt ho).2
  rw [eq]
  obtain ⟨B,E,_,_,_⟩:=read_after_selector obs.frame h.live
  have bf : physicalB p.n out=physicalB p.n scan:=by
    unfold physicalB
    rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have ef : physicalE p.n out=physicalE p.n scan:=by
    unfold physicalE
    rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold stateEnergy
  rw [bf,ef,B,E]

end NLARootIndividualReference
end
