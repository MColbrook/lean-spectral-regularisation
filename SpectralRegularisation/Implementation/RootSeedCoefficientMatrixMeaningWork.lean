module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixOutputWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientInverseWork

@[expose] public section

/-! Interpretation of the actual coefficient-matrix and inverse arrays.
The polynomial and Krylov equalities are supplied by the preceding executed
seed construction, not by an execution callback. Imported algebra is reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem Output.upper_meaning {q R : ℕ} {initial f : MachineState}
    (h : Output q R initial f) (H : CMatrix (initial.indices 0))
    (hCoeff : ∀ j, j ≤ initial.indices 0 →
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) j=(Matrix.charpoly H).coeff j) :
    NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (upperBase q R initial) f.memory=
      NLARootSeedCoefficientMatrix.coefficientUpper H := by
  ext row col
  change NLAPolynomialDegree.readComplex f.memory (upperBase q R initial)
    (row.val*initial.indices 0+col.val)=_
  rw [Nat.mul_comm row.val (initial.indices 0),
    h.data.upper_values row.val row.isLt col.val col.isLt]
  unfold NLARootSeedCoefficientMatrix.coefficientUpper
  split_ifs with hij
  · exact hCoeff _ (by omega)
  · rfl

theorem Output.product_meaning {q R : ℕ} {initial f : MachineState}
    (h : Output q R initial f) (H : CMatrix (initial.indices 0))
    (hCoeff : ∀ j, j ≤ initial.indices 0 →
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) j=(Matrix.charpoly H).coeff j)
    (hK : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19) initial.memory=
      NLARootSeedKrylov.krylovMatrix H) :
    NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial) f.memory=
      NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H := by
  rw [h.data.product,hK,h.upper_meaning H hCoeff]
  rfl

theorem Output.inverse_meaning {q R : ℕ} {initial f : MachineState}
    (h : Output q R initial f) (H : CMatrix (initial.indices 0))
    (hCoeff : ∀ j, j ≤ initial.indices 0 →
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) j=(Matrix.charpoly H).coeff j)
    (hK : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19) initial.memory=
      NLARootSeedKrylov.krylovMatrix H)
    (hUnit : IsUnit (NLARootSeedKrylov.krylovMatrix H)) :
    NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (inverseBase q R initial) f.memory=
      (NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹ := by
  have hLeft : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (inverseBase q R initial)
      f.memory*NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H=1 := by
    rw [←h.product_meaning H hCoeff hK]
    exact h.data.inverse_left
  have hRUnit := NLARootSeedCoefficientMatrix.candidateCoefficientMatrix_isUnit H hUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hRUnit
  calc
    _ = NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (inverseBase q R initial) f.memory*
        (NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H*
          (NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hdet,mul_one]
    _ = (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (inverseBase q R initial) f.memory*
        NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)*
          (NLARootSeedCoefficientMatrix.candidateCoefficientMatrix H)⁻¹ := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hLeft,one_mul]

theorem Output.product_norm_le {q R : ℕ} {initial f : MachineState}
    (h : Output q R initial f) (H : CMatrix (initial.indices 0))
    (hCoeff : ∀ j, j ≤ initial.indices 0 →
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 26) j=(Matrix.charpoly H).coeff j)
    (hK : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19) initial.memory=
      NLARootSeedKrylov.krylovMatrix H) (hNorm : ‖H‖ ≤ 2) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial) f.memory‖ ≤
      ((initial.indices 0:ℕ):ℝ)^2*(6:ℝ)^(initial.indices 0) := by
  rw [h.product_meaning H hCoeff hK]
  exact NLARootSeedCoefficientBounds.candidateCoefficientMatrix_norm_le_six_pow H hNorm

end NLARootSeedCoefficientMatrixMachine
end
