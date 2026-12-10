module

public import SpectralRegularisation.Implementation.StructuredInverseDFSTreeBudgetWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSLeafBudget
open NLAUniformThinProductRuntime

theorem small_leaf_power (N w : ℕ) (hN : 1 ≤ N) (hw : 1 ≤ w) (hSize : N ≤ 2*w)
    (ω : ℝ) (hTwo : 2 ≤ ω) :
    (N:ℝ)^ω ≤ (2:ℝ)^(ω-2)*sizeWeight N w ω := by
  have hPos : (0:ℝ)<N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hBound : (N:ℝ) ≤ 2*(w:ℝ) := by exact_mod_cast hSize
  have hPower := Real.rpow_le_rpow hPos.le hBound (by linarith : 0 ≤ ω-2)
  calc
    (N:ℝ)^ω = (N:ℝ)^((2:ℝ)+(ω-2)) := by congr 1;ring
    _ = (N:ℝ)^(2:ℝ)*(N:ℝ)^(ω-2) := Real.rpow_add hPos _ _
    _ = (N:ℝ)^2*(N:ℝ)^(ω-2) := by rw [Real.rpow_two]
    _ ≤ (N:ℝ)^2*(2*(w:ℝ))^(ω-2) := mul_le_mul_of_nonneg_left hPower (sq_nonneg _)
    _ = (2:ℝ)^(ω-2)*sizeWeight N w ω := by
      rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ w)]
      simp only [sizeWeight,Nat.max_eq_right hN,Nat.max_eq_right hw]
      ring

end NLAStructuredInverseDFSLeafBudget

