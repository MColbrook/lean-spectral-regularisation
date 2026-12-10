module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootRecurrentPencilConjugateWork
public import SpectralRegularisation.Implementation.RootPencilFromRepeatedSelectionWork
public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPencil
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootRecurrentSelector NLARootLiteralFirstSelection NLARootRecurrentPhase
open scoped Matrix.Norms.L2Operator

/-- Adapted from RootSelectedRepeatedConjugateWork. The ledger provides the norm of the current physical reference. -/
theorem round_selected_pencil_conjugate {p : Parameters} {A base : CMatrix p.n} {b ready f g a raw : MachineState}
    {round : ℕ} {k t : ℕ} (h : RoundObservation p A base round b ready f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (mem : a.memory=g.memory) (ix : ∀ i,needed i → a.indices i=g.indices i)
    (ex : execute NLARootFirstIndividualPencil.program t {a with pc:=0}=some raw)
    (hf : Halted NLARootFirstIndividualPencil.program raw) :
      raw.indices 126020+2*p.n≤raw.indices 31 ∧ NLAIndividualMatrixVector.readVector p.n raw.memory (raw.indices 126020)=
        (fun i=>star (NLAIndividualMatrixVector.readVector p.n g.memory (g.indices 110013) i)) :=by
  let ref:=h
  have spans:=h.live
  have nd:=(frame.ports 0 (by decide)).trans ref.dimension
  obtain ⟨n0,nodespan,leftspan,rightspan,value,_,_⟩:=NLARootRecurrentDirection.retained_views nd
    (frame_spans frame spans) res
  have nodes' : nodes p.n a=physicalValues p.n b:=by
    calc
      nodes p.n a=nodes p.n g:=by
        funext i
        change NLAPolynomialDegree.readComplex a.memory (a.indices 120004) i.val=NLAPolynomialDegree.readComplex g.memory (g.indices 120004) i.val
        rw [mem,ix 120004 (by decide)]
      _=_:=value.trans (read_after_selector frame spans).2.2.2.2
  have nn:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ ref.left_inverse ref.diagonalization h.ledger.norm
  have pair:=pencil_conjugate_vector a raw ((ix 0 (by decide)).trans n0)
    (by simpa only [ix 120004 (by decide),ix 31 (by decide)] using nodespan)
    (by simpa only [ix 110012 (by decide),ix 31 (by decide)] using leftspan)
    (by simpa only [ix 110013 (by decide),ix 31 (by decide)] using rightspan)
    (by rw [nodes'];exact nn) ex hf
  have row : NLAIndividualMatrixVector.readVector p.n a.memory (a.indices 110013)=
      NLAIndividualMatrixVector.readVector p.n g.memory (g.indices 110013):=by rw [mem,ix 110013 (by decide)]
  rw [row] at pair
  exact pair
end NLARootRecurrentPencil
end
