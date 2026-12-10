module

public import SpectralRegularisation.Implementation.RootIndividualRoundPairNormalizeWork
public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootRecurrentPhase NLARootIndividualCoordinateCall

/-- The paired rank-one writes and physical normalization determine the
root input frontier exactly, for the reference retained at any iteration. -/
theorem round_pair_root_frontier {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {p : Parameters} {A base : CMatrix p.n} {b r f g phase tr final : MachineState}
    {j k ticks : ℕ} (h : RoundObservation p A base j b r f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (fr : UpdateFrame p.n g phase)
    (ex : execute (NLARootFirstIndividualUpdate.pairProgram sch) ticks {phase with pc:=0}=some tr)
    (hx : Halted (NLARootFirstIndividualUpdate.pairProgram sch) tr)
    (cl : Columns p.n {tr with pc:=0} final) :
    (packed final).indices 31=NLARootFirstIndividualUpdate.singleEnd q R p.n
      (NLARootFirstIndividualUpdate.singleEnd q R p.n (phase.indices 31))+2*p.n+2*p.n+4 := by
  obtain ⟨_,bs,es,us,vs,_⟩:=NLARootRecurrentDirection.round_trial_inputs h h.frame res
  have B : phase.indices 120001+2*(p.n*p.n)≤phase.indices 31:=by
    rw [fr.ports 120001 (by decide)];exact bs.trans fr.grows
  have E : phase.indices 118000+2*(p.n*p.n)≤phase.indices 31:=by
    rw [fr.ports 118000 (by decide)];exact es.trans fr.grows
  have U : phase.indices 110014+2*p.n≤phase.indices 31:=by
    rw [fr.ports 110014 (by decide)];exact us.trans fr.grows
  have V : phase.indices 110015+2*p.n≤phase.indices 31:=by
    rw [fr.ports 110015 (by decide)];exact vs.trans fr.grows
  have pair:=NLARootFirstIndividualUpdate.pair_end sch hq {phase with pc:=0} rfl fr.dimension B E U V ex hx
  have finish : (packed final).indices 31=tr.indices 31+2*p.n+2*p.n+4:=
    (packed_words final).2.2.2.2.2.2.2.2.2.2.1.trans cl.ending
  rw [finish,pair]

end NLARootIndividualReference
end
