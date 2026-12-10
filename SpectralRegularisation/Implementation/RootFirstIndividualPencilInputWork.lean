module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilPairWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilCoordinatesWork

@[expose] public section

/-! The actual pair ABI is ordinary-row: outerProduct x (star y)
multiplies x_i*y_j. The physically conjugated auxiliary buffer is not
used as its row input. All polynomial meanings use adjusted directions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

def inputMatrix (n : ℕ) (initial conjugated : MachineState) : CMatrix n :=
  NLAFFTClientReferenceCauchyPencilCharpolyValues.representedMatrix n 0
    (initial.indices 120004) (arena n (initial.indices 31)) (arena n (initial.indices 31))
    (arena n (initial.indices 31)) (paired conjugated).memory

def inputOuter (n : ℕ) (initial conjugated : MachineState) : CMatrix n :=
  outerProduct
    (NLAFFTClientReferenceCauchyPencilCharpolyValues.lambdaVector n (initial.indices 110012) (paired conjugated).memory)
    (fun j=>star (NLAFFTClientReferenceCauchyPencilCharpolyValues.lambdaVector n
      (initial.indices 110013) (paired conjugated).memory j))

theorem inputMatrix_eq {n : ℕ} {initial conjugated : MachineState}
    (hc : Conjugated n initial conjugated)
    (hl : initial.indices 120004+2*n ≤ initial.indices 31) :
    inputMatrix n initial conjugated=Matrix.diagonal (NLARootLiteralFirstSelection.nodes n initial) := by
  unfold inputMatrix
  rw [width_zero_matrix]
  congr 1
  funext i
  change NLAPolynomialDegree.readComplex (paired conjugated).memory (initial.indices 120004) i.val=_
  rw [paired_memory]
  exact hc.read_before _ n i.val hl i.isLt

theorem inputOuter_eq {n : ℕ} {initial conjugated : MachineState}
    (hc : Conjugated n initial conjugated)
    (hx : initial.indices 110012+2*n ≤ initial.indices 31)
    (hy : initial.indices 110013+2*n ≤ initial.indices 31) :
    inputOuter n initial conjugated=NLARootLocalStagePotential.rowOuter
      (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110012))
      (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110013)) := by
  ext i j
  change NLAPolynomialDegree.readComplex (paired conjugated).memory (initial.indices 110012) i.val*
    star (star (NLAPolynomialDegree.readComplex (paired conjugated).memory (initial.indices 110013) j.val))=_
  rw [star_star,paired_memory,hc.read_before _ n i.val hx i.isLt,hc.read_before _ n j.val hy j.isLt]
  rfl

theorem input_charpoly {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (t : ℂ) :
    (B n initial+t • F n initial).charpoly=
      (inputMatrix n initial conjugated+t • inputOuter n initial conjugated).charpoly := by
  rw [inputMatrix_eq hc h.reference.nodes_span,
    inputOuter_eq hc (penalty_direction_spans h 110012 (by decide))
      (penalty_direction_spans h 110013 (by decide))]
  obtain ⟨hLeft,hRight⟩:=penalty_coordinate_meaning h
  rw [hLeft,hRight]
  unfold B F
  rw [h.reference.diagonalization]
  exact ordinary_rankone_charpoly _ _ _ _ _ h.reference.inverse.1 h.reference.inverse.2 t

theorem input_polynomials {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) :
    (inputMatrix n initial conjugated).charpoly=P n initial ∧
      (inputMatrix n initial conjugated+inputOuter n initial conjugated).charpoly=
        (B n initial+F n initial).charpoly := by
  constructor
  · simpa only [zero_smul,add_zero,P] using (input_charpoly h hc 0).symm
  · simpa only [one_smul] using (input_charpoly h hc 1).symm

end NLARootFirstIndividualPencil
end
