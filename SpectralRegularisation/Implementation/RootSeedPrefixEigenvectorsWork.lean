module

public import SpectralRegularisation.Implementation.RootSeedPrefixTargetDataWork

@[expose] public section

/-! Actual F columns are independent and satisfy the updated H34 equations.
The target product supplies its roots through the reviewed adjugate-column
identity, without an eigenvector or root oracle in the executed prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixEigenvectors
open Polynomial Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedTargetProductProgram
  NLARootSeedPrefixTargetData NLARootSeedCoefficientMatrix NLAMatrixMemoryRefinement
  NLASeedEigenvectorDirectMeaning NLARootSeedPhysicalGramVector
open scoped BigOperators

theorem readMatrix_eq_matrixWords (n base : ℕ) (memory : ℕ → ℝ) :
    readMatrix memory base n=matrixWords n base memory := by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  rfl

theorem left_isUnit {source current : MachineState} (h : Data source current) :
    IsUnit (readMatrix current.memory (current.indices 29) (current.indices 0)) := by
  rw [readMatrix_eq_matrixWords,h.coefficient_data.meaning.2.2.1]
  exact candidateCoefficientMatrix_isUnit _ h.coefficient_data.meaning.2.1

theorem f_linearIndependent {source initial final : MachineState} (h : Data source initial)
    (hF : NLASeedEigenvectorDirect.Result initial final) :
    LinearIndependent ℂ (matrixColumn (final.indices 0) (final.indices 91060) final.memory) := by
  apply NLASeedEigenvectorGramBridge.result_euclidean_columns_linearIndependent hF (left_isUnit h)
  have hi := h.node_injective
  rw [←h.dimension] at hi
  exact hi

theorem f_eigenvectors {source initial final : MachineState} (h : Data source initial)
    (hF : NLASeedEigenvectorDirect.Result initial final) (j : Fin (initial.indices 0)) :
    Matrix.toEuclideanCLM (n:=Fin (initial.indices 0)) (𝕜:=ℂ)
        (readMatrix final.memory (final.indices 34) (initial.indices 0))
        (matrixColumn (initial.indices 0) (final.indices 91060) final.memory j)=
      readComplex initial.memory (initial.indices 91051) j •
        matrixColumn (initial.indices 0) (final.indices 91060) final.memory j := by
  let H := matrixWords (initial.indices 0) (initial.indices 16) initial.memory
  let nodes : Fin (initial.indices 0) → ℂ := fun i => readComplex initial.memory (initial.indices 91051) i
  let V := descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)
  have hV (i k : Fin (initial.indices 0)) : V i k=nodes k^(initial.indices 0-1-i.val) := rfl
  have hUnit := h.coefficient_data.meaning.2.1
  have hPos : 0 < initial.indices 0 := lt_of_lt_of_le (by decide) h.coefficient_data.dimension
  have hTarget : targetPolynomial initial=∏ i : Fin (initial.indices 0),(X-C (nodes i)) := target_polynomial_fin initial
  have hEig := NLARootSeedEigenvectorProduct.assigned_coefficient_column H hPos hUnit
    (targetPolynomial initial) h.monic h.degree nodes hTarget V hV j
  have hLeft : readMatrix initial.memory (initial.indices 29) (initial.indices 0)=candidateCoefficientMatrix H := by
    rw [readMatrix_eq_matrixWords]
    exact h.coefficient_data.meaning.2.2.1
  have hOutputH : readMatrix final.memory (final.indices 34) (initial.indices 0)=
      NLARootSeedPoleAssignment.assignedRowMatrix H hPos (NLARootSeedRowInterpolation.correctionRow H (targetPolynomial initial)) := by
    rw [hF.metadata 34 (by decide) (by decide) (by decide),readMatrix_eq_matrixWords]
    have hm := NLARootSeedInverseMachine.matrix_below (initial.indices 0) (initial.indices 34)
      (initial.indices 31) initial final h.h_end hF.prefix
    rw [hm]
    exact h.assigned
  rw [hOutputH,NLASeedEigenvectorGramBridge.result_euclidean_column_product hF j,hLeft]
  apply PiLp.ext
  intro i
  change (NLARootSeedPoleAssignment.assignedRowMatrix H hPos
      (NLARootSeedRowInterpolation.correctionRow H (targetPolynomial initial))).mulVec
      (fun r => (candidateCoefficientMatrix H*V) r j) i =
    (nodes j • (fun r => (candidateCoefficientMatrix H*V) r j)) i
  exact congrFun hEig i

end NLARootSeedPrefixEigenvectors
end
