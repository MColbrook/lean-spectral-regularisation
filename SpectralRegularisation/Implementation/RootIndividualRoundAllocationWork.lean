module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactScanWork
public import SpectralRegularisation.Implementation.RootIndividualRoundDirectionsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLARootTerminalCompact NLARootRecurrentSelector

/-- Determinism transports the compact scan bound to any halted execution
of the same literal selector, so existing callers can reuse the bound. -/
theorem stored_scan_frontier {p : Parameters} {A base : CMatrix p.n} {j v : ℕ}
    {b f : MachineState} (h : StoredRound p A base j b) (ctl : RoundControls p b)
    (lay : Layout p.n b) (ex : execute secondSelector v {b with pc:=0}=some f)
    (hx : Halted secondSelector f) : f.indices 31≤3000*(p.n+1)^2*p.L := by
  obtain ⟨u,r,g,eg,hg,_,_,front⟩:=compacted_round_scan h ctl lay
  have tie:=(execute_halted_trace_unique _ _ _ _ _ _ ex eg hx hg).2
  rwa [tie]

/-- The sign and coordinate-adjustment producer allocates only quadratic
space beyond the live selector frontier. All addresses refer to its actual
Result, rather than a separately supplied mathematical direction. -/
theorem stored_direction_frontier {p : Parameters} {A base : CMatrix p.n} {j v k : ℕ}
    {b r f g : MachineState} (h : StoredRound p A base j b) (ctl : RoundControls p b)
    (lay : Layout p.n b) (obs : RoundObservation p A base j b r f)
    (ex : execute secondSelector v {b with pc:=0}=some f) (hx : Halted secondSelector f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k) :
    g.indices 31≤14000*(p.n+1)^2*p.L := by
  have front:=stored_scan_frontier h ctl lay ex hx
  obtain ⟨_,_,_,dim,fr,_⟩:=NLARootRecurrentDirection.ports f
  have nd:=dim.trans ((obs.frame.ports 0 (by decide)).trans obs.dimension)
  have bound:=res.frontier_bound
  rw [nd,fr] at bound
  have area : (p.n+1)^2≤(p.n+1)^2*p.L:=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((p.n+1)^2) p.level_positive
  nlinarith only [bound,front,area]

end NLARootIndividualReference
end
