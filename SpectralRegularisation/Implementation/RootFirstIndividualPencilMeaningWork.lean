module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilOutputWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilInputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

theorem returned_polynomial_words {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks) :
    (∀ i : ℕ,i < n+1 → NLAPolynomialDegree.readComplex (returned kernel).memory
      (coefficientBase n (initial.indices 31)) i=(P n initial).coeff i) ∧
    (∀ i : ℕ,i < n+1 → NLAPolynomialDegree.readComplex (returned kernel).memory
      (NLAFFTClientReferenceCauchyPencilPairProgram.p1Base n (coefficientBase n (initial.indices 31))) i=
        (B n initial+F n initial).charpoly.coeff i) ∧
    (∀ i : ℕ,i < n+1 → NLAPolynomialDegree.readComplex (returned kernel).memory
      (NLAFFTClientReferenceCauchyPencilPairProgram.qBase n (coefficientBase n (initial.indices 31))) i=
        (Q n initial).coeff i) := by
  obtain ⟨hP,hP1⟩:=input_polynomials h hc
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [returned_memory_eq]
    exact (hp.p i hi).trans (congrArg (fun q : Polynomial ℂ=>q.coeff i) hP)
  · intro i hi
    rw [returned_memory_eq]
    exact (hp.p1 i hi).trans (congrArg (fun q : Polynomial ℂ=>q.coeff i) hP1)
  · intro i hi
    rw [returned_memory_eq]
    have hQ : (inputMatrix n initial conjugated).charpoly-
        (inputMatrix n initial conjugated+inputOuter n initial conjugated).charpoly=Q n initial := by
      rw [hP,hP1]
      rfl
    exact (hp.q i hi).trans (congrArg (fun q : Polynomial ℂ=>q.coeff i) hQ)

theorem returned_pencil {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks) (t : ℂ) :
    (B n initial+t • F n initial).charpoly=P n initial-Polynomial.C t*Q n initial := by
  obtain ⟨hP,hP1⟩:=input_polynomials h hc
  have he:= (input_charpoly h hc t).trans (hp.pencil t)
  change (B n initial+t • F n initial).charpoly=
    (inputMatrix n initial conjugated).charpoly-Polynomial.C t*
      ((inputMatrix n initial conjugated).charpoly-
        (inputMatrix n initial conjugated+inputOuter n initial conjugated).charpoly) at he
  rw [hP,hP1] at he
  exact he

end NLARootFirstIndividualPencil
end
