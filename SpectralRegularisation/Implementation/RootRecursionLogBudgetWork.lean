module

public import SpectralRegularisation.Implementation.RootRecursionLocalBudgetWork
public import SpectralRegularisation.Implementation.RootRecursionLogSizeWork

@[expose] public section

/-! Absolute polynomial-logarithmic bound for the derived invocation budget.
The real powers and logarithms appear only in proof bounds, never in code.
The actual recursive execution endpoint is composed in a separate module. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionLogBudget
open NLARootRecursionLocalBudget NLARootRecursionLogSize
  NLARootRecursionGlobalWords NLARootRecursionPositiveMass

def rootCoefficient : ℝ := 3000*localCoefficient*(10000000:ℝ)^4+8

theorem root_coefficient_positive : 0<rootCoefficient := by
  have h:=coefficient_positive
  dsimp only [rootCoefficient]
  positivity

theorem budget_log_bound (n bits arena : ℕ) :
    budget n bits arena≤localCoefficient*(10000000:ℝ)^4*(inputLog n bits arena:ℝ)^12 := by
  have hScale : (globalScale n bits arena:ℝ)≤10000000*(inputLog n bits arena:ℝ)^3 := by
    exact_mod_cast global_scale_input_log n bits arena
  have hPow:=pow_le_pow_left₀ (by positivity : 0≤(globalScale n bits arena:ℝ)) hScale 4
  have hGrow:=mul_le_mul_of_nonneg_left hPow coefficient_positive.le
  dsimp only [budget]
  convert hGrow using 1 <;> ring

theorem time_bound_from_budget (n bits arena ticks : ℕ)
    (h : (ticks:ℝ)≤(3000*budget n bits arena)*weight n+8) :
    (ticks:ℝ)≤rootCoefficient*weight n*(inputLog n bits arena:ℝ)^12 := by
  have hB:=budget_log_bound n bits arena
  have hGrow:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤3000)) (weight_nonneg n)
  have hL : (1:ℝ)≤(inputLog n bits arena:ℝ) := by exact_mod_cast input_log_positive n bits arena
  have hPow : (1:ℝ)≤(inputLog n bits arena:ℝ)^12 := by
    have hNat:=Nat.pow_le_pow_left (input_log_positive n bits arena) 12
    exact_mod_cast hNat
  have hMax : (1:ℝ)≤((max 1 n:ℕ):ℝ) := by exact_mod_cast Nat.le_max_left 1 n
  have hWeight : (1:ℝ)≤weight n := hMax.trans (max_le_weight n)
  have hTail:=mul_le_mul hWeight hPow (by norm_num : (0:ℝ)≤1) (weight_nonneg n)
  simp only [one_mul] at hTail
  dsimp only [rootCoefficient]
  nlinarith only [h,hGrow,hTail]

end NLARootRecursionLogBudget
end
