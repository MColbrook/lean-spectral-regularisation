module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperReverseWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientBoundsWork

@[expose] public section

/-! Statement-level interpretation of the executed intermediate upper table.
The coefficient equality is derived from the actual preceding characteristic
program when this routine is composed into the seed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem data_upper_matrix (n : ℕ) (H : CMatrix n) (initial f : MachineState)
    (hcount : initial.indices 0=n) (hData : Data initial f)
    (hCoeff : ∀ j, j ≤ n → NLAPolynomialDegree.readComplex initial.memory
      (initial.indices 15) j=(Matrix.charpoly H).coeff j) :
    NLARootSeedKrylovWordBridge.matrixWords n (initial.indices 17) f.memory=
      NLARootSeedCoefficientMatrix.coefficientUpper H := by
  ext row col
  change NLAPolynomialDegree.readComplex f.memory (initial.indices 17) (row.val*n+col.val)=_
  have hr : row.val < initial.indices 0 := by rw [hcount]; exact row.isLt
  have hc : col.val < initial.indices 0 := by rw [hcount]; exact col.isLt
  have hv := hData.upper_values row.val hr col.val hc
  rw [hcount] at hv
  rw [Nat.mul_comm row.val n,hv]
  unfold NLARootSeedCoefficientMatrix.coefficientUpper
  split_ifs with hij
  · exact hCoeff _ (by omega)
  · rfl

theorem data_upper_isUnit (n : ℕ) (H : CMatrix n) (initial f : MachineState)
    (hcount : initial.indices 0=n) (hData : Data initial f)
    (hCoeff : ∀ j, j ≤ n → NLAPolynomialDegree.readComplex initial.memory
      (initial.indices 15) j=(Matrix.charpoly H).coeff j) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords n (initial.indices 17) f.memory) := by
  rw [data_upper_matrix n H initial f hcount hData hCoeff,Matrix.isUnit_iff_isUnit_det,
    NLARootSeedCoefficientMatrix.coefficientUpper_det]
  exact isUnit_one

theorem data_upper_norm_le (n : ℕ) (H : CMatrix n) (initial f : MachineState)
    (hcount : initial.indices 0=n) (hData : Data initial f)
    (hCoeff : ∀ j, j ≤ n → NLAPolynomialDegree.readComplex initial.memory
      (initial.indices 15) j=(Matrix.charpoly H).coeff j)
    (hH : ‖H‖ ≤ 2) :
    ‖NLARootSeedKrylovWordBridge.matrixWords n (initial.indices 17) f.memory‖ ≤
      (n:ℝ)*(3:ℝ)^n := by
  rw [data_upper_matrix n H initial f hcount hData hCoeff]
  exact NLARootSeedCoefficientMatrix.coefficientUpper_norm_le H ((3:ℝ)^n)
    (by positivity) (fun j _ => NLARootSeedCoefficientBounds.charpoly_coefficient_bound H hH j)

end NLARootSeedCoefficientUpperMachine
end
