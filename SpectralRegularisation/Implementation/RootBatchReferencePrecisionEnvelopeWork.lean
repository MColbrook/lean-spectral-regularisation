module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionBudgetWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecision

/-- A row of either separately scaled reference has dual norm at most twice
the projector norm once the corresponding primal column has norm at least
one half. The nearest gap is at most four on the radius-two spectral disk. -/
theorem reference_product_bound (P gap dualNorm : ℝ) (unit : 1 ≤ P)
    (dual : dualNorm ≤ 2*P) (positive : 0 < gap) (cap : gap ≤ 4) :
    max 1 dualNorm * max 1 gap⁻¹ ≤ 8*(P/gap) := by
  have first : max 1 dualNorm ≤ 2*P := max_le (by linarith) dual
  have second : max 1 gap⁻¹ * gap ≤ 4 := by
    by_cases big : 1 ≤ gap⁻¹
    · rw [max_eq_right big,inv_mul_cancel₀ positive.ne']
      norm_num
    · rw [max_eq_left (le_of_not_ge big),one_mul]
      exact cap
  have s0 : 0 ≤ max 1 gap⁻¹ := le_trans zero_le_one (le_max_left _ _)
  rw [←mul_div_assoc]
  apply (le_div_iff₀ positive).2
  calc
    max 1 dualNorm * max 1 gap⁻¹ * gap ≤ (2*P)*(max 1 gap⁻¹*gap) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first s0) positive.le
    _ ≤ (2*P)*4 := mul_le_mul_of_nonneg_left second (by linarith)
    _ = _ := by ring

/-- Multiplicative statement of the manuscript's bit requirement. Taking
base-two logs yields the sum of the two nonnegative logs, including the
dimension floor. Extra individual accuracy is charged to the label weight. -/
theorem precision_envelope (n L w : ℕ) (r P gap dualNorm : ℝ)
    (dimension : (n:ℝ) ≤ (2:ℝ)^L) (floor : Nat.clog 2 (2*n) ≤ L)
    (radius : 0<r) (inverseRadius : r⁻¹ ≤ (2:ℝ)^(42+5*L))
    (unit : 1≤P) (primalDual : dualNorm ≤ 2*P) (gp : 0<gap) (gc : gap≤4)
    (weighted : r*(P/gap) ≤ (2:ℝ)^20 * (n:ℝ) * 2^w) :
    (2:ℝ)^(20*Nat.clog 2 (2*n)) * (max 1 dualNorm * max 1 gap⁻¹) ≤
      (2:ℝ)^recordBits L w := by
  have ratio : P/gap ≤ (2:ℝ)^(62+6*L+w) := by
    calc
      _ = (r*(P/gap))*r⁻¹ := by field_simp
      _ ≤ ((2:ℝ)^20*(n:ℝ)*2^w)*(2:ℝ)^(42+5*L) :=
        mul_le_mul weighted inverseRadius (inv_nonneg.mpr radius.le) (by positivity)
      _ ≤ ((2:ℝ)^20*2^L*2^w)*2^(42+5*L) := by gcongr
      _ = _ := by simp only [←pow_add];congr 1;omega
  have total : 20*Nat.clog 2 (2*n)+3+(62+6*L+w) ≤ recordBits L w := by
    apply le_trans _ (precision_bit_window L w).1
    unfold sharedBits
    omega
  calc
    _ ≤ (2:ℝ)^(20*Nat.clog 2 (2*n))*(8*(P/gap)) :=
      mul_le_mul_of_nonneg_left (reference_product_bound P gap dualNorm unit primalDual gp gc) (by positivity)
    _ ≤ (2:ℝ)^(20*Nat.clog 2 (2*n))*(8*2^(62+6*L+w)) := by gcongr
    _ = (2:ℝ)^(20*Nat.clog 2 (2*n)+3+(62+6*L+w)) := by rw [pow_add,pow_add];ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) total

end NLARootBatch.ReferencePrecision
end
