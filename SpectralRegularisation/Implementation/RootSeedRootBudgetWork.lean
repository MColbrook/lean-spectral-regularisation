module

public import SpectralRegularisation.Implementation.RootSeedPrecisionLogWork
public import SpectralRegularisation.Implementation.RootSeedTargetTreeClockWork
public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionDyadicWork
public import SpectralRegularisation.Implementation.RootSeedRootJitterProgramWork
public import SpectralRegularisation.Implementation.TaylorTranslationRuntimeWork

@[expose] public section

/-! Original-input logarithmic bound for the actual root-stage budget.
The arena exponent A is an internal obligation on the executed coefficient
allocator. No root execution, clock or address oracle is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRootBudget
open DeterministicSpectralRegularisation NLARootSeedRealPrecisionExecution
  NLARootSeedOriginalLog NLARootSeedPrecisionLog NLARootSeedTriangularSubstitutionDyadic
  NLARootGlobalExponentBudget NLARootRecursionLogBudget NLARootRecursionPositiveMass
open scoped Matrix.Norms.L2Operator

def preparationCoefficient : ℝ := NLATaylorTranslationRuntime.translationConstant 1+129

def rootBudgetCoefficient (A : ℕ) : ℝ := rootCoefficient*((A:ℝ)+100)^12+preparationCoefficient+88

theorem preparation_coefficient_positive : 0 < preparationCoefficient := by
  have h := NLATaylorTranslationRuntime.translationConstant_positive 1
  unfold preparationCoefficient
  positivity

theorem root_budget_coefficient_positive (A : ℕ) : 0 < rootBudgetCoefficient A := by
  have h := root_coefficient_positive
  have hP := preparation_coefficient_positive
  unfold rootBudgetCoefficient
  positivity

theorem preparation_cubic (n : ℕ) :
    (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ) ≤ preparationCoefficient*((n:ℝ)+1)^3 := by
  have ht := NLATaylorTranslationRuntime.clock_le_real_power 1 n (by decide)
  norm_num [Real.rpow_two] at ht
  have hk : (Nat.clog 2 (n+1):ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast NLARootSeedTargetTreeClock.tree_depth_le_dimension (n+1)
  have hn : (1:ℝ) ≤ (n:ℝ)+1 := by
    have h := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [h]
  have h23 : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3 := pow_le_pow_right₀ hn (by decide)
  have h13 : (n:ℝ)+1 ≤ ((n:ℝ)+1)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
  have hOne : (1:ℝ) ≤ ((n:ℝ)+1)^3 := one_le_pow₀ hn
  have hScale := mul_le_mul_of_nonneg_left h23 (NLATaylorTranslationRuntime.translationConstant_positive 1).le
  unfold NLARootCirclePreparationExecution.preparationClock preparationCoefficient
  push_cast at ht ⊢
  nlinarith only [ht,hk,hScale,h13,hOne]

theorem weight_cubic (n : ℕ) : weight n ≤ ((n:ℝ)+1)^3 := by
  have hm : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast Nat.le_max_left 1 n
  have hPower := Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (19/10:ℝ) ≤ 3)
  have hPowerNat : weight n ≤ ((max 1 n:ℕ):ℝ)^3 := by
    rw [←Real.rpow_natCast _ 3]
    exact hPower
  have hBase : ((max 1 n:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show max 1 n ≤ n+1 by omega)
  exact hPowerNat.trans (pow_le_pow_left₀ (by positivity) hBase 3)

theorem actual_root_budget_bound (s : MachineState) (A : ℕ) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hArena : NLARootCirclePreparationProgram.workspaceEnd 2 (s.indices 0) (s.indices 31)+1 ≤
      2^(A*countLevel s)) :
    NLARootSeedRootJitterProgram.rootBudget s ≤
      rootBudgetCoefficient A*((s.indices 0:ℝ)+1)^3*
        (logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  let L := countLevel s
  let G := logBudget ((s.indices 0:ℝ)/s.registers 89)
  let N := ((s.indices 0:ℝ)+1)^3
  have hCover : 64*(s.indices 0:ℝ)/s.registers 89 ≤ (2:ℝ)^L := by
    have h := NLARootRealDyadicCount.ceiling_spec (countInput s)
    simpa only [L,countLevel,countInput,mul_comm (s.indices 0:ℝ) 64] using h
  have hLevel : 1 ≤ L := cover_level_positive (s.indices 0) L (s.registers 89) hn hd hu hCover
  have hNat : s.indices 0 ≤ 2^L := by
    exact_mod_cast cover_dimension (s.indices 0) L (s.registers 89) hd hu hCover
  have hInput := inputLog_bound (s.indices 0) L
    (NLARootCirclePreparationProgram.workspaceEnd 2 (s.indices 0) (s.indices 31)) A hLevel hNat hArena
  have hInputReal : (NLARootRecursionLogSize.inputLog (s.indices 0)
      (NLARootSeedRootJitterProgram.precisionBits s)
      (NLARootCirclePreparationProgram.workspaceEnd 2 (s.indices 0) (s.indices 31)):ℝ) ≤ ((A:ℝ)+100)*G := by
    have hCast : (NLARootRecursionLogSize.inputLog (s.indices 0) (NLARootSeedActualRootBounds.seedBits (s.indices 0) L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 (s.indices 0) (s.indices 31)):ℝ) ≤ ((A:ℝ)+100)*(L:ℝ) := by
      exact_mod_cast hInput
    have hc := actual_countLevel_le s hn hd hu
    exact hCast.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have hPow := pow_le_pow_left₀ (by positivity) hInputReal 12
  have hWeight := weight_cubic (s.indices 0)
  have hMul := mul_le_mul hWeight hPow (by positivity)
    (by positivity : (0:ℝ) ≤ N)
  have hMain := mul_le_mul_of_nonneg_left hMul root_coefficient_positive.le
  have hG : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans
    (logBudget_ge_seven (s.indices 0) (s.registers 89) hn hd hu)
  have hGPow : 1 ≤ G^12 := one_le_pow₀ hG
  have hPrep := preparation_cubic (s.indices 0)
  have hPrepScale := mul_le_mul_of_nonneg_left hGPow
    (show 0 ≤ preparationCoefficient*N by exact mul_nonneg preparation_coefficient_positive.le (by positivity))
  have hBase : (1:ℝ) ≤ (s.indices 0:ℝ)+1 := by
    have h := (Nat.cast_nonneg (s.indices 0) : (0:ℝ) ≤ s.indices 0)
    linarith only [h]
  have hN : (s.indices 0:ℝ)+1 ≤ N := by
    simpa only [N,pow_one] using pow_le_pow_right₀ hBase (by decide : 1 ≤ 3)
  have hOne : (1:ℝ) ≤ N := one_le_pow₀ hBase
  have hTail : 11*(s.indices 0:ℝ)+77 ≤ 88*N := by nlinarith only [hN,hOne]
  have hTailScale := mul_le_mul_of_nonneg_left hGPow (show 0 ≤ 88*N by positivity)
  have hExpand : rootCoefficient*(N*(((A:ℝ)+100)*G)^12)=
      rootCoefficient*((A:ℝ)+100)^12*N*G^12 := by rw [mul_pow];ring
  rw [hExpand] at hMain
  unfold NLARootSeedRootJitterProgram.rootBudget rootBudgetCoefficient
  change _ ≤ (rootCoefficient*((A:ℝ)+100)^12+preparationCoefficient+88)*N*G^12
  nlinarith only [hPrep,hMain,hPrepScale,hTail,hTailScale]

end NLARootSeedRootBudget
end
