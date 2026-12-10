module

public import SpectralRegularisation.Implementation.VectorSquaredSumDataWork
public import SpectralRegularisation.Implementation.CauchyDenseCanonicalDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorSquaredSumMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLACauchyDenseCanonicalData
open NLAVectorSquaredSumProgram NLAVectorSquaredSumData NLAMatrixVectorNormBridge
open scoped BigOperators Matrix.Norms.L2Operator

theorem value_column_norm (n B : ℕ) (memory : ℕ→ℝ) (j : Fin n) :
    value n n (B+2*j.val) memory=‖columnMatrix (rawMatrix memory B n n) j‖^2 := by
  rw [NLASourceDiagonalisationAccuracy.column_norm_square]
  unfold value
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.sq_norm]
  simp only [rawMatrix,readComplex,Complex.normSq_mk]
  have ha : B+2*j.val+2*n*i.val=B+2*(i.val*n+j.val) := by ring
  rw [ha]
  ring

end NLAVectorSquaredSumMeaning
