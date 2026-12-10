module

public import SpectralRegularisation.Implementation.RootRepeatedDirectionViewsWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalPencilWork
public import SpectralRegularisation.Implementation.RootIndividualRoundDirectionsWork
public import SpectralRegularisation.Implementation.RootPencilFromRepeatedSelectionWork
public import SpectralRegularisation.Implementation.SeedOriginalCompleteMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPencil
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootRecurrentSelector NLARootFirstIndividualPencil NLARootLiteralFirstSelection

/-- Supply every mathematical and memory premise of the later characteristic
pencil from the selected reference, an actual direction result, and copies
of the seven input pointers. -/
theorem from_round {p : Parameters} {A base : CMatrix p.n} {b ready f g a : MachineState}
    {round : ℕ} {k : ℕ} (h : RoundObservation p A base round b ready f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (mem : a.memory=g.memory) (ptr : ∀ i,needed i → a.indices i=g.indices i) :
    let B:=physicalB p.n b
    let F:=rowOuter (col p.n a 110014) (col p.n a 110015)
    let Q:=B.charpoly-(B+F).charpoly
    ∃ (t : ℕ) (last : MachineState),execute program t {a with pc:=0}=some last ∧ Halted program last ∧
      t≤clock p.n ∧ NLAExponentialWeightCoefficientProgram.coefficientInput last=
        NLAExponentialWeightCoefficientProgram.coefficientInput a ∧
      (∀ j : ℕ,j<p.n+1 →
        NLAPolynomialDegree.readComplex last.memory (last.indices 126150) j=B.charpoly.coeff j ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126151) j=(B+F).charpoly.coeff j ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126152) j=Q.coeff j) ∧
      (∀ y : ℂ,(B+y • F).charpoly=B.charpoly-Polynomial.C y*Q) := by
  let ref:=h
  have spans:=h.live
  have old:=read_after_selector frame spans
  have nd:=(frame.ports 0 (by decide)).trans ref.dimension
  obtain ⟨n0,nodespan,leftspan,rightspan,value,left,right⟩:=NLARootRecurrentDirection.retained_views nd
    (frame_spans frame spans) res
  have nodes' : nodes p.n a=physicalValues p.n b:=by
    calc
      nodes p.n a=nodes p.n g:=by
        funext i
        change NLAPolynomialDegree.readComplex a.memory (a.indices 120004) i.val=NLAPolynomialDegree.readComplex g.memory (g.indices 120004) i.val
        rw [mem,ptr 120004 (by decide)]
      _=_:=value.trans old.2.2.2.2
  have cols (i : ℕ) (hi : needed i) : col p.n a i=col p.n g i:=by simp only [col,mem,ptr i hi]
  have nn:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ ref.left_inverse ref.diagonalization h.ledger.norm
  apply physical_pencil a ((ptr 0 (by decide)).trans n0)
    (by simpa only [ptr 120004 (by decide),ptr 31 (by decide)] using nodespan)
    (by simpa only [ptr 110012 (by decide),ptr 31 (by decide)] using leftspan)
    (by simpa only [ptr 110013 (by decide),ptr 31 (by decide)] using rightspan)
    (by rw [nodes'];exact nn) (physicalB p.n b) (physicalX p.n b) (physicalW p.n b)
    ref.right_inverse ref.left_inverse (by rw [nodes'];exact ref.diagonalization)
  · rw [cols 110012 (by decide),cols 110014 (by decide),←old.2.2.2.1];exact left
  · rw [cols 110013 (by decide),cols 110015 (by decide),←old.2.2.1];exact right
end NLARootRecurrentPencil
end
