module

public import SpectralRegularisation.Implementation.RootRepeatedPriorWordsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLARootRecurrentPhase NLAMatrixMemoryRefinement
  NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator

/-- direction_prior_words for the reference retained at an arbitrary iteration. -/
theorem round_direction_prior_words {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState}
    {round : ℕ} {k : ℕ} (h : RoundObservation p A base round b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    PriorWords (roundPencil h g) (readVector p.n g.memory (g.indices 110015)) g :=by
  have n0:=(frame.ports 0 (by decide)).trans h.dimension
  have live:=frame_spans frame h.live
  obtain ⟨_,nl,_,_,vals,_,_⟩:=NLARootRecurrentDirection.retained_views n0 live res
  obtain ⟨us,vs,lw,rw0,_⟩:=round_direction_coordinates h frame res wt
  have views:=read_after_selector frame h.live
  obtain ⟨_,_,_,dim,fr,mem⟩:=NLARootRecurrentDirection.ports f
  have a:=res.output_spans 110014 (by decide)
  rw [fr] at a
  have grow:f.indices 31≤g.indices 31:=by omega
  have lowMem (i : ℕ) (hi : i < f.indices 31) : g.memory i=f.memory i:=
    (res.persistent.memory i (Or.inl (fr ▸ hi))).trans (congrFun mem i)
  have xp : g.indices 120002=f.indices 120002:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have wp : g.indices 120003=f.indices 120003:=res.persistent.high _ (by decide) (Or.inr (by decide))
  have xs : f.indices 120002+2*(p.n*p.n)≤f.indices 31:=by simpa only [Nat.mul_assoc] using live.right
  have ws : f.indices 120003+2*(p.n*p.n)≤f.indices 31:=by simpa only [Nat.mul_assoc] using live.inverse
  refine ⟨vals.trans views.2.2.2.2,?_,?_,lw,rw0,nl,xp ▸ xs.trans grow,wp ▸ ws.trans grow,us,vs⟩
  · rw [xp,NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ _ _ xs lowMem,NLARootInstalledArrayViews.matrix_words]
    exact views.2.2.1
  · rw [wp,NLAIndividualAllocatedDirectionsState.matrix_prefix p.n _ _ _ _ ws lowMem,NLARootInstalledArrayViews.matrix_words]
    exact views.2.2.2.1
end NLARootIndividualReference
end
