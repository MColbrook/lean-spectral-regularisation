module

public import SpectralRegularisation.Implementation.RootOutputLiteralMemoryShift
public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork
public import SpectralRegularisation.Implementation.RootSeedTriangularViewsWork

@[expose] public section

/-! Address-shift lemmas reused from submission/SpectralRegularisation/LiteralCandidateAssemblyInput.lean.
The final two identities identify the matrix and node readers used by the output suffix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInstalledArrayViews
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAFFTClientCauchyDenseCanonicalData NLARootIndividualReference NLAResolventTrueVectors
theorem shift_readMatrix (t v : MachineState) (k n a : ℕ)
    (h : ∀ i,t.memory (k+i)=v.memory i) :
    readMatrix t.memory (k+a) n=readMatrix v.memory a n := by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,Nat.add_assoc,h]

theorem shift_queries (t v : MachineState) (k a n : ℕ)
    (h : ∀ i,t.memory (k+i)=v.memory i) :
    (fun i : Fin n=>NLAPolynomialDegree.readComplex t.memory (k+a) i.val)=
    (fun i : Fin n=>NLAPolynomialDegree.readComplex v.memory a i.val) := by
  funext i
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,Nat.add_assoc,h]

theorem frontier_bounds (n x w z : ℕ) :
    let F:=x+w+z+6*(n*n)+2*n+2
    2+2*n*n≤F ∧ x+2*n*n≤F ∧ w+2*n*n≤F ∧ z+2*n≤F ∧ 6*n*n+2*n≤F := by
  dsimp only
  simp only [Nat.mul_assoc]
  omega


theorem matrix_words (s : MachineState) (a n : ℕ) :
    readMatrix s.memory a n=rawMatrix s.memory a n n := by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  simp only [rawMatrix,Nat.mul_comm]

theorem node_words (s : MachineState) (n : ℕ) :
    (fun i : Fin n=>NLAPolynomialDegree.readComplex s.memory (s.indices 120004) i.val)=physicalValues n s := rfl
end NLARootInstalledArrayViews
end
