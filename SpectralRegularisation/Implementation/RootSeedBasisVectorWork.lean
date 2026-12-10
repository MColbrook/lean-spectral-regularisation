module

public import SpectralRegularisation.Implementation.RootSeedBasisUnitWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def vectorWords (n base : ℕ) (memory : ℕ → ℝ) : Fin n → ℂ :=
  fun row => NLAPolynomialDegree.readComplex memory base row.val

theorem entryValue_mulVec (n V X : ℕ) (memory : ℕ → ℝ) (row : Fin n) :
    NLAOrdinaryRectangularProductWords.entryValue memory 1 n V X row.val 0=
      (NLARootSeedKrylovWordBridge.matrixWords n V memory).mulVec (vectorWords n X memory) row :=by
  change (∑k ∈ Finset.range n, NLAPolynomialDegree.readComplex memory V (row.val*n+k)*
      NLAPolynomialDegree.readComplex memory X (k*1+0))=
    ∑k : Fin n, NLAPolynomialDegree.readComplex memory V (row.val*n+k.val)*
      NLAPolynomialDegree.readComplex memory X k.val
  simp only [Nat.mul_one,Nat.add_zero]
  exact Finset.sum_range _

theorem conjugation_last_vector {s i j : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s)
    (hI : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs)
    (hJ : NLARootSeedConjugationMachine.Output
      {conjugationState s {i with pc:=0} with pc:=0} j) :
    vectorWords (s.indices 0) (s.indices 21) j.memory=
      NLARootSeedKrylov.krylovVector
        (NLARootSeedInitializedMachine.reducedH {run captureAssignments s with pc:=0} pairs)
        (s.indices 0) :=by
  have hXB : s.indices 21+2*s.indices 0 ≤ s.indices 23 :=by
    have hx:=hL.xy
    have hy:=hL.yb
    omega
  funext row
  exact (framed_read_two {conjugationState s {i with pc:=0} with pc:=0} j
    (s.indices 20) (s.indices 0*s.indices 0) (s.indices 23) (s.indices 0*s.indices 0)
    (s.indices 21) (s.indices 0) hJ.outside (Or.inr hL.wx) (Or.inl hXB)
    row.val row.isLt).trans (hI.vector row)

theorem last_vector_value {s i j l : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s)
    (hI : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs)
    (hJ : NLARootSeedConjugationMachine.Output
      {conjugationState s {i with pc:=0} with pc:=0} j)
    (hWords : ∀row < s.indices 0,
      NLAPolynomialDegree.readComplex l.memory (s.indices 22) row=
        NLAOrdinaryRectangularProductWords.entryValue j.memory 1 (s.indices 0)
          (s.indices 18) (s.indices 21) row 0) :
    vectorWords (s.indices 0) (s.indices 22) l.memory=
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory).mulVec
        (NLARootSeedKrylov.krylovVector
          (NLARootSeedInitializedMachine.reducedH {run captureAssignments s with pc:=0} pairs)
          (s.indices 0)) :=by
  have hVec:=conjugation_last_vector hL hI hJ
  have hV : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) j.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory :=
    hJ.vmatrix
  funext row
  change NLAPolynomialDegree.readComplex l.memory (s.indices 22) row.val=_
  rw [hWords row.val row.isLt,entryValue_mulVec,hV,hVec]
  rfl

end NLARootSeedBasisMachine
end
