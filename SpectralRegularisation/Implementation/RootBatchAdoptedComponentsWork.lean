module

public import SpectralRegularisation.Implementation.RootBatchAdoptedBasisDifferenceWork

@[expose] public section

/-! Scale-compatible component bounds, with the original label retained.
A lower bound for each dual row follows from the same-index component
of the true two-sided inverse identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLASourceDiagonalisationAccuracy NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

theorem dual_times_column {n : ℕ} (W X : CMatrix n) (inv : W*X=1) (i : Fin n) :
    rowMatrix W i * columnMatrix X i = (1:Matrix (Fin 1) (Fin 1) ℂ) := by
  ext j k
  fin_cases j;fin_cases k
  simpa only [rowMatrix,columnMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.one_apply_eq] using congrFun (congrFun inv i) i

theorem true_row_lower {n : ℕ} (W X : CMatrix n) (inv : W*X=1) (i : Fin n) (cap : ‖columnMatrix X i‖≤2) :
    (1/2:ℝ)≤‖rowMatrix W i‖ := by
  have product:=Matrix.l2_opNorm_mul (rowMatrix W i) (columnMatrix X i)
  rw [dual_times_column W X inv i,norm_one] at product
  have le:=mul_le_mul_of_nonneg_left cap (norm_nonneg (rowMatrix W i))
  linarith

theorem corrected_component_limits {n r s : ℕ} {D : SourceData n r s} {z : Fin n→ℂ} (C : Choices D z)
    (η : ℝ) (hp : 0≤η) (ho : η≤1) (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*n))
    (W : CMatrix n) (inv : W*candidateBasis C=1) (op : ‖W‖≤2*D.H^(32*n)) (i : Fin n) :
    ‖columnMatrix (candidateBasis C) i‖≤(21/20)*‖columnMatrix (trueBasis C) i‖ ∧
    ‖rowMatrix W i‖≤(21/20)*‖rowMatrix (trueDual C) i‖ := by
  have close (i : Fin n) : ‖z i-D.μ i‖≤D.H⁻¹^(60*n):=(fine i).trans (source_radius_100_le_60 D η hp ho)
  obtain ⟨cb,wb⟩:=adopted_basis_error C η hp ho fine W inv op
  have cDiff : ‖columnMatrix (candidateBasis C) i-columnMatrix (trueBasis C) i‖≤1/100:=
    (matrix_column_norm_le (candidateBasis C-trueBasis C) i).trans cb
  have rDiff : ‖rowMatrix W i-rowMatrix (trueDual C) i‖≤1/50:=
    (matrix_row_norm_le (W-trueDual C) i).trans wb
  have nu:=scaled_column_norms C i (close i)
  have lower:=true_row_lower (trueDual C) (trueBasis C) (true_dual_inverse C close).1 i nu.2.2.2
  constructor
  · have := norm_sub_norm_le (columnMatrix (candidateBasis C) i) (columnMatrix (trueBasis C) i)
    linarith only [this,cDiff,nu.2.2.1]
  · have := norm_sub_norm_le (rowMatrix W i) (rowMatrix (trueDual C) i)
    linarith only [this,rDiff,lower]

end NLARootBatch
end
