module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCheckpointWork
public import SpectralRegularisation.Implementation.RootIndividualRoundChargedStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence

theorem compact_individual_checkpoint {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (h : IndividualCheckpoint p A base j s) :
    ∃ (t : ℕ) (f : MachineState),execute compact t {s with pc:=0}=some f ∧ Halted compact f ∧
      t≤12*compactEnd p.n+96 ∧ Layout p.n f ∧ IndividualCheckpoint p A base j f ∧
      f.indices 114016=s.indices 114016 ∧ stateEnergy p f=stateEnergy p s := by
  obtain ⟨trial,proxy,mat⟩:=h.stored.materialized
  have ctl : LoopControls p s:=⟨h.controls.delta,h.controls.radius,h.controls.level⟩
  obtain ⟨t,f,ex,hx,ct,layout,words,_,re,ix⟩:=compact_raw_frame mat.dimension h.stored.live ctl
  obtain ⟨m,sp,norms,ledger⟩:=compact_transport mat h.stored.normalized h.stored.ledger layout words
  obtain ⟨B,E,X,W,V⟩:=compact_views layout words
  have c : RoundControls p f:=
    ⟨(ix _ (by decide) (by decide)).trans h.controls.level,
      (re _ (by decide)).trans h.controls.radius,(re _ (by decide)).trans h.controls.delta,
      (re _ (by decide)).trans h.controls.scanRadius,(re _ (by decide)).trans h.controls.threshold,
      (ix _ (by decide) (by decide)).trans h.controls.allowance⟩
  have flag:=ix 114016 (by decide) (by decide)
  obtain ⟨b,r,a,obs,word,x,w,v⟩:=h.prediction
  have predicted : IndividualCheckpoint p A base j f :=
    ⟨⟨h.stored.seed,ledger,⟨trial,proxy,m⟩,sp,norms⟩,c,b,r,a,obs,flag.trans word,
      X.trans x,W.trans w,V.trans v⟩
  exact ⟨t,f,ex,hx,ct,layout,predicted,flag,by unfold stateEnergy;rw [B,E]⟩

end NLARootIndividualReference
end
