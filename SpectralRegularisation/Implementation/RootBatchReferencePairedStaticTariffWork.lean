module

public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialSetupBillWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTauRealBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem actual_cutoff_linear (n : ℕ) (n1 : 1 ≤ n) : spatialCutoff n ≤ 2*n := by
  have h := (spatial_cutoff_real n n1).2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast n1
  have hs : (n:ℝ)^(23/192:ℝ) ≤ n := by
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = _ := Real.rpow_one _
  exact_mod_cast h.le.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))

/-- The extra setup bill of the two immutable spatial caches includes the paired allocation,
the program transfer, and the complete fixed control-register guard. -/
theorem paired_static_tariff (n L τ x y guard C : ℕ) (n1 : 1 ≤ n)
    (right : x ≤ C*(n+1)^2*(τ+15)*(L+1)) (left : y ≤ C*(n+1)^2*(τ+15)*(L+1)) :
    11+(x+1+y)+7*guard ≤ (16*C+7*guard+12)*n^2*(τ+14)*(L+1) := by
  let E := n^2*(τ+14)*(L+1)
  have e1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (by omega)) (by omega)
  have sq : (n+1)^2 ≤ 4*n^2 := by nlinarith only [n1]
  have side : C*(n+1)^2*(τ+15)*(L+1) ≤ 8*C*E := by
    calc
      _ ≤ C*(4*n^2)*(2*(τ+14))*(L+1) := by gcongr <;> omega
      _ = _ := by dsimp [E];ring
  have extra : 7*guard+12 ≤ (7*guard+12)*E := Nat.le_mul_of_pos_right _ e1
  calc
    _ ≤ 8*C*E+8*C*E+(7*guard+12)*E := by omega
    _ = _ := by dsimp [E];ring
end NLARootBatch.MomentGeometry
end
