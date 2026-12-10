module

public import SpectralRegularisation.Implementation.RootIndividualRoundFrontierGuardWork
public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation

def roundLookahead : Program := keepRoundControls (NLARootIndividualFrontier.guarded secondSelector)

theorem keep_control_ports (code : Program) (s last : MachineState) (t : ℕ) {p : Parameters}
    (controls : RoundControls p s) (ex : execute code t {s with pc:=0}=some last) (halt : Halted code last) :
    ∃ out, execute (keepRoundControls code) (t+22) {s with pc:=0}=some out ∧
      Halted (keepRoundControls code) out ∧ RoundControls p out ∧ out.memory=last.memory ∧
      ∀ i≤140000, i≠91010 → i≠107800 → i≠114004 → out.indices i=last.indices i := by
  obtain ⟨mid,em,hm,mm,md,mr,ml,_,mi⟩:=NLARootPenaltyParameters.guarded_run code s last t ex halt
  obtain ⟨out,eo,ho,om,rad,thr,mode,_,ix,rs⟩:=
    NLARootSelectorParameters.guarded_run_reals _ s mid _ em hm
  refine ⟨out,?_,ho,⟨(ix _ (by decide) (by decide) (by decide)).trans (ml.trans controls.level),
    (rs _ (by decide) (by decide) (by decide)).trans (mr.trans controls.radius),
    (rs _ (by decide) (by decide) (by decide)).trans (md.trans controls.delta),
    rad.trans controls.scanRadius,thr.trans controls.threshold,mode.trans controls.allowance⟩,
    om.trans mm,?_⟩
  · rw [show t+22=5+1+(5+1+t+1+4)+1+4 by omega]; exact eo
  · intro i hi h1 h2 h3; exact (ix i hi h3 h2).trans (mi i hi h1 h2)

theorem lookahead_code {p : Parameters} {s raw : MachineState} {t : ℕ}
    (controls : RoundControls p s) (ex : execute secondSelector t {s with pc:=0}=some raw)
    (hx : Halted secondSelector raw) :
    ∃ out,execute roundLookahead (t+27) {s with pc:=0}=some out ∧ Halted roundLookahead out ∧
      RoundControls p out ∧ out.memory=raw.memory ∧ out.indices 31=s.indices 31 ∧
      ∀ i≤140000,i≠31 → i≠91010 → i≠107800 → i≠114004 → out.indices i=raw.indices i := by
  obtain ⟨b,eb,hb,mem,fr,ix,_⟩:=NLARootIndividualFrontier.guarded_run _ s raw t ex hx
  obtain ⟨out,eo,ho,ctl,mem',ix'⟩:=keep_control_ports _ s b _ controls eb hb
  refine ⟨out,?_,ho,ctl,mem'.trans mem,(ix' 31 (by decide) (by decide) (by decide) (by decide)).trans fr,?_⟩
  · rw [show t+27=2+1+t+1+1+22 by omega]; exact eo
  · intro i hi a d e f; exact (ix' i hi d e f).trans (ix i hi a)

end NLARootIndividualReference
end
