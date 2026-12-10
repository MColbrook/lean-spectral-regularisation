module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilEndpointWork
public import SpectralRegularisation.Implementation.RootRecurrentAdjustedPenaltyWork

@[expose] public section

/-! Generalisation of RootFirstIndividualPencilInputWork and MeaningWork to a
later simple reference with an arbitrary stored real/imaginary coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace NLARootRecurrentPencil
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootFirstIndividualPencil NLAIndividualMatrixVector NLARootLiteralFirstSelection

attribute [local irreducible] NLARootFirstIndividualPencil.size NLARootFirstIndividualPencil.returned NLARootFirstIndividualPencil.program

theorem coefficient_pc (s : MachineState) (pc : ℕ) : NLAExponentialWeightCoefficientProgram.coefficientInput {s with pc:=pc}=NLAExponentialWeightCoefficientProgram.coefficientInput s := rfl

def col (n : ℕ) (s : MachineState) (port : ℕ) := readVector n s.memory (s.indices port)

theorem physical_pencil {n : ℕ} (a : MachineState) (dim : a.indices 0=n)
    (nodesLive : a.indices 120004+2*n≤a.indices 31)
    (xLive : a.indices 110012+2*n≤a.indices 31) (yLive : a.indices 110013+2*n≤a.indices 31)
    (nn : ∀ i : Fin n,‖nodes n a i‖≤2) (B X W : CMatrix n)
    (xw : X*W=1) (wx : W*X=1) (diag : B=X*(diagonal (nodes n a))*W)
    (left : col n a 110012=W.mulVec (col n a 110014))
    (right : col n a 110013=Matrix.vecMul (col n a 110015) X) :
    let F:=rowOuter (col n a 110014) (col n a 110015)
    let Q:=B.charpoly-(B+F).charpoly
    ∃ (t : ℕ) (last : MachineState),execute program t {a with pc:=0}=some last ∧ Halted program last ∧
      t≤clock n ∧ NLAExponentialWeightCoefficientProgram.coefficientInput last=
        NLAExponentialWeightCoefficientProgram.coefficientInput a ∧
      (∀ j : ℕ,j<n+1 →
        NLAPolynomialDegree.readComplex last.memory (last.indices 126150) j=B.charpoly.coeff j ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126151) j=(B+F).charpoly.coeff j ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126152) j=Q.coeff j) ∧
      (∀ z : ℂ,(B+z • F).charpoly=B.charpoly-Polynomial.C z*Q) := by
  let a0:={a with pc:=0}
  obtain ⟨t,j,c,k,run,halt,cost,hc,hp⟩:=actual_execution n a0 rfl dim nodesLive xLive yLive (fun i hi=>nn ⟨i,hi⟩)
  let F:=rowOuter (col n a 110014) (col n a 110015)
  have spec (z : ℂ) : (B+z • F).charpoly=(inputMatrix n a0 c+z • inputOuter n a0 c).charpoly := by
    rw [inputMatrix_eq hc nodesLive,inputOuter_eq hc xLive yLive]
    change (B+z • F).charpoly=(diagonal (nodes n a)+z • rowOuter (col n a 110012) (col n a 110013)).charpoly
    rw [diag,left,right]
    exact ordinary_rankone_charpoly _ _ _ _ _ xw wx z
  have P0 : (inputMatrix n a0 c).charpoly=B.charpoly:=by simpa only [zero_smul,add_zero] using (spec 0).symm
  have P1 : (inputMatrix n a0 c+inputOuter n a0 c).charpoly=(B+F).charpoly:=by simpa only [one_smul] using (spec 1).symm
  have Q0 : (inputMatrix n a0 c).charpoly-(inputMatrix n a0 c+inputOuter n a0 c).charpoly=B.charpoly-(B+F).charpoly :=by rw [P0,P1]
  obtain ⟨_,_,_,_,_,p0,p1,q0,_,_⟩:=returned_values (initial:=a0) dim hc hp
  refine ⟨t,{returned k with pc:=size},run,halt,cost,?_,?_,?_⟩
  · exact (coefficient_pc (returned k) size).trans ((@returned_coefficient n j a0 c k hc hp).trans (coefficient_pc a 0))
  · intro j hj
    change NLAPolynomialDegree.readComplex (returned k).memory ((returned k).indices 126150) j=_ ∧
      NLAPolynomialDegree.readComplex (returned k).memory ((returned k).indices 126151) j=_ ∧
      NLAPolynomialDegree.readComplex (returned k).memory ((returned k).indices 126152) j=_
    rw [p0,p1,q0,returned_memory_eq]
    exact ⟨(hp.p j hj).trans (congrArg (fun q : Polynomial ℂ=>q.coeff j) P0),
      (hp.p1 j hj).trans (congrArg (fun q : Polynomial ℂ=>q.coeff j) P1),
      (hp.q j hj).trans (congrArg (fun q : Polynomial ℂ=>q.coeff j) Q0)⟩
  · intro z
    have H:=(spec z).trans (hp.pencil z)
    change (B+z • F).charpoly=(inputMatrix n a0 c).charpoly-Polynomial.C z*
      ((inputMatrix n a0 c).charpoly-(inputMatrix n a0 c+inputOuter n a0 c).charpoly) at H
    simpa only [P0,P1] using H
end NLARootRecurrentPencil
end
