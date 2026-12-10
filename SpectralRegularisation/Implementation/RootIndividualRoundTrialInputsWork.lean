module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootRepeatedDirectionViewsWork
public import SpectralRegularisation.Implementation.RootRepeatedFittedCertificateWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentDirection
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootReferenceContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirections NLAMatrixMemoryRefinement

/-- Physical array premises from the arbitrary round, using the array preservation proof of trial_inputs. -/
theorem round_trial_inputs {p : NLARootLocalStagePotential.Parameters} {A base : CMatrix p.n}
    {b ready f g : MachineState} {round : ℕ} {k : ℕ}
    (h : RoundObservation p A base round b ready f) (frame : Frame b f) (res : Result (input f) g k) :
    g.indices 0=p.n ∧ g.indices 120001+2*(p.n*p.n)≤g.indices 31 ∧
    g.indices 118000+2*(p.n*p.n)≤g.indices 31 ∧ g.indices 110014+2*p.n≤g.indices 31 ∧
    g.indices 110015+2*p.n≤g.indices 31 ∧ NLARootFirstIndividualPencil.B p.n g=physicalB p.n b ∧
    physicalE p.n g=physicalE p.n b ∧ NLARootFirstIndividualPencil.F p.n g=NLARootRecurrentPenalty.adjusted p.n g := by
  have spans:=h.live
  have live:=frame_spans frame spans
  have nd:=(frame.ports 0 (by decide)).trans h.dimension
  obtain ⟨dim,pe,pu,pv,err⟩:=physical_frame nd live res
  obtain ⟨_,_,_,_,fr,mem⟩:=ports f
  have bptr : g.indices 120001=f.indices 120001:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have sp : f.indices 120001+2*(p.n*p.n)≤f.indices 31:=by simpa only [Nat.mul_assoc] using live.current
  have vec:=res.output_spans 110014 (by decide)
  have gr : f.indices 31≤g.indices 31:=by rw [fr] at vec;omega
  have prev:=read_after_selector frame spans
  refine ⟨dim,by rw [bptr];exact sp.trans gr,pe,pu,pv,?_,err.trans prev.2.1,?_⟩
  · have mb:=NLARootLiteralFirstSelection.matrix_prefix p.n 120001 f g bptr sp (fun j hj=>
      (res.persistent.memory j (Or.inl (fr ▸ hj))).trans (congrFun mem j))
    apply mb.trans
    unfold NLARootLiteralFirstSelection.matrix
    rw [NLARootInstalledArrayViews.matrix_words];exact prev.1
  · rfl
end NLARootRecurrentDirection
end
