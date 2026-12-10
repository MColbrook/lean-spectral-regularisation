module

public import SpectralRegularisation.Implementation.RootIndividualPhaseReferenceFrameWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseCoordinatesWork

@[expose] public section

/-! Facts about the old arrays at their preserved addresses, valid in
any extension of the actual phase's live memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

theorem phase_old_words {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (mem : ℕ→ℝ) (keep : ∀ i,i < a.indices 31 → mem i=a.memory i) :
    let r:=dirPencil h.prior.prior.direction.reference
    let v:=readVector p.n dirs.memory (dirs.indices 110015)
    readMatrix mem (a.indices 120002) p.n=r.X ∧ readMatrix mem (a.indices 120003) p.n=r.W ∧
      readVector p.n mem (a.indices 120004)=r.eigenvals ∧ readVector p.n mem (a.indices 110012)=r.W.mulVec r.u ∧
      readVector p.n mem (a.indices 110013)=vecMul v r.X ∧
      a.indices 110012+2*p.n≤a.indices 31 ∧ a.indices 110013+2*p.n≤a.indices 31 := by
  intro r v
  let pp:=h.prior
  let e:=pp.prior
  obtain ⟨x,w,l⟩:=phase_reference h
  obtain ⟨_,_,_,_,_,_,_,row,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ e.direction e.called
  obtain ⟨uls,_,ul,_,_⟩:=phase_coordinate_inputs h
  have vs : a.indices 110013+2*p.n≤a.indices 31:=by
    rw [(h.direction_words 110013 (by decide)).1,h.frontier]
    exact NLARootFirstIndividualPhase.direction_spans pp 110013 (by decide)
  have rr : readVector p.n a.memory (a.indices 110013)=vecMul v r.X:=
    (h.direction_words 110013 (by decide)).2.trans ((pp.direction_words 110013 (by decide)).2.trans
      ((e.direction_words 110013 (by decide)).2.trans row))
  exact ⟨(NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ h.reference.x_span keep).trans x,
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ h.reference.w_span keep).trans w,
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ h.reference.nodes_span keep).trans l,
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ uls keep).trans ul,
    (NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ vs keep).trans rr,uls,vs⟩

end NLARootIndividualReference
end
