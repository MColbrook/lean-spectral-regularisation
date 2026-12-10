module

public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork
public import SpectralRegularisation.Implementation.RootTerminalRawCompactFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

/-- Compact all five live arrays after an arbitrary accepted reference, while
preserving the six controls of the accelerated individual iteration. -/
theorem compact_stored_round {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (h : StoredRound p A base j s) (controls : RoundControls p s) :
    ∃ (t : ℕ) (f : MachineState),execute compact t {s with pc:=0}=some f ∧ Halted compact f ∧
      t≤12*compactEnd p.n+96 ∧ Layout p.n f ∧ StoredRound p A base j f ∧ RoundControls p f ∧
      physicalB p.n f=physicalB p.n s ∧ physicalE p.n f=physicalE p.n s ∧
      physicalX p.n f=physicalX p.n s ∧ physicalW p.n f=physicalW p.n s ∧
      physicalValues p.n f=physicalValues p.n s := by
  obtain ⟨trial,proxy,mat⟩:=h.materialized
  have ctl : LoopControls p s:=⟨controls.delta,controls.radius,controls.level⟩
  obtain ⟨t,f,ex,hx,ct,layout,words,_,re,ix⟩:=compact_raw_frame mat.dimension h.live ctl
  obtain ⟨m,sp,norms,ledger⟩:=compact_transport mat h.normalized h.ledger layout words
  have c : RoundControls p f:=
    ⟨(ix 91010 (by decide) (by decide)).trans controls.level,
      (re _ (by decide)).trans controls.radius,(re _ (by decide)).trans controls.delta,
      (re _ (by decide)).trans controls.scanRadius,(re _ (by decide)).trans controls.threshold,
      (ix 114004 (by decide) (by decide)).trans controls.allowance⟩
  exact ⟨t,f,ex,hx,ct,layout,⟨h.seed,ledger,⟨trial,proxy,m⟩,sp,norms⟩,c,compact_views layout words⟩

end NLARootIndividualReference
end
