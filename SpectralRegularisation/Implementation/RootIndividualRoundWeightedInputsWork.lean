module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootPencilFromRepeatedSelectionWork
public import SpectralRegularisation.Implementation.RootWeightedPencilFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPencil
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootRecurrentSelector NLARootLiteralFirstSelection NLARootRecurrentPhase
open scoped Matrix.Norms.L2Operator

/-- Adapted from RootSecondIndividualWeightedInputsWork. The ledger provides the norm of the current physical reference. -/
theorem round_weighted_inputs {p : Parameters} {A base : CMatrix p.n} {b ready f g a raw : MachineState}
    {round : ℕ} {k t : ℕ} (h : RoundObservation p A base round b ready f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (mem : a.memory=g.memory) (ix : ∀ i,needed i → a.indices i=g.indices i)
    (radius : a.registers 106180=p.radius)
    (ex : execute NLARootFirstIndividualPencil.program t {a with pc:=0}=some raw)
    (hf : Halted NLARootFirstIndividualPencil.program raw) :
    let B:=physicalB p.n b
    ∀ (F : CMatrix p.n) (c : ℂ),NLAExponentialWeightCoefficientProgram.coefficientInput raw=c →
      (∀ i : ℕ,i<p.n+1 → NLAPolynomialDegree.readComplex raw.memory (raw.indices 126150) i=B.charpoly.coeff i ∧
        NLAPolynomialDegree.readComplex raw.memory (raw.indices 126152) i=(B.charpoly-(B+F).charpoly).coeff i) →
      WeightedInputs p.n B.charpoly (B.charpoly-(B+F).charpoly) p.radius c raw := by
  intro B F c eq words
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
  have layout:=pencil_frame a raw ((ix 0 (by decide)).trans n0)
    (by simpa only [ix 120004 (by decide),ix 31 (by decide)] using nodespan)
    (by simpa only [ix 110012 (by decide),ix 31 (by decide)] using leftspan)
    (by simpa only [ix 110013 (by decide),ix 31 (by decide)] using rightspan)
    (by rw [nodes'];exact nn) ex hf
  have mon (M : CMatrix p.n) : Polynomial.IsMonicOfDegree M.charpoly p.n :=
    ⟨by simpa only [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim M,Matrix.charpoly_monic M⟩
  have positive:=lt_of_lt_of_le (by decide : 0<2) p.order
  refine ⟨layout.dimension,layout.radius.trans radius,?_,(mon B).2,(NLARootTerminalContinuation.terminal_ledger_window h.seed h.ledger).2.2.2.2,(mon B).1,
    Polynomial.IsMonicOfDegree.natDegree_sub_lt (Nat.ne_of_gt positive) (mon B) (mon (B+F)),
    layout.p_live,layout.q_live,layout.node_live,fun i hi=>(words i hi).1,fun i hi=>(words i hi).2⟩
  rw [eq,sub_self,norm_zero];norm_num
end NLARootRecurrentPencil
end
