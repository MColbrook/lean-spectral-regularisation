module

public import SpectralRegularisation.Implementation.RootRepeatedPhysicalCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundFittedGainWork
public import SpectralRegularisation.Implementation.RootRepeatedDirectionViewsWork
public import SpectralRegularisation.Implementation.RootSecondIndividualOldValueLowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

/-- recurrent_direction_coordinates for the reference retained at an arbitrary iteration. -/
theorem round_direction_coordinates {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState}
    {round : ℕ} {k : ℕ} (h : RoundObservation p A base round b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let ref:=roundPencil h g
    let row:=readVector p.n g.memory (g.indices 110015)
    let L:=readVector p.n g.memory (g.indices 110012)
    let R:=readVector p.n g.memory (g.indices 110013)
    g.indices 110012+2*p.n≤g.indices 31 ∧ g.indices 110013+2*p.n≤g.indices 31 ∧ L=ref.W.mulVec ref.u ∧
      R=vecMul row ref.X ∧ ∀ i : Fin p.n,L i≠0 ∧ R i≠0 :=by
  intro ref row L R
  have nd:=(frame.ports 0 (by decide)).trans h.dimension
  have cert:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res wt
  obtain ⟨_,_,ls,rs,_,le,ri⟩:=NLARootRecurrentDirection.retained_views nd
    (frame_spans frame h.live) res
  have view:=read_after_selector frame h.live
  rw [view.2.2.2.1] at le
  rw [view.2.2.1] at ri
  refine ⟨ls,rs,le,ri,?_⟩
  let X:=physicalX p.n b
  let W:=physicalW p.n b
  let u0:=readVector p.n g.memory (g.indices 110010)
  let v0:=readVector p.n g.memory (g.indices 110011)
  have th:=threshold_positive (lt_of_lt_of_le (by decide : 0<2) p.order) X W
  obtain ⟨uc,vc⟩:=adjusted_reference_coordinates X W h.right_inverse h.left_inverse u0 v0
  intro i
  constructor
  · have eq : L=W.mulVec (adjustedColumn X W u0):=by rw [←cert.left_formula];exact le
    rw [eq,uc]
    exact norm_pos_iff.mp (th.trans_le (coordinateFloor_properties _ th _).1)
  · have eq : R=vecMul (adjustedRow X W v0) X:=by rw [←cert.right_formula];exact ri
    rw [eq,vc]
    exact norm_pos_iff.mp (th.trans_le (coordinateFloor_properties _ th _).1)
end NLARootIndividualReference
end
