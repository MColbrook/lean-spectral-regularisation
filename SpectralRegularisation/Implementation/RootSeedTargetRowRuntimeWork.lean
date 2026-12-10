module

public import SpectralRegularisation.Implementation.RootSeedRootRuntimeProfileWork
public import SpectralRegularisation.Implementation.RootSeedTargetRowProgramWork

@[expose] public section

/-! A uniform cubic/polylogarithmic rate for the actual target-pole and
row-assignment programs. The polynomial frontier profile is explicit;
the separately checked executed coefficient allocator will supply it. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowRuntime
open DeterministicSpectralRegularisation NLARootSeedRootRuntimeProfile
  NLARootSeedOriginalLog NLARootGlobalExponentBudget NLARootSeedTargetTreeClock

def targetRowCoefficient (K degree : ℕ) : ℝ :=
  rootJitterCoefficient K degree+treeCoefficient+1000

theorem target_row_coefficient_positive (K degree : ℕ) :
    0 < targetRowCoefficient K degree := by
  have hR := root_jitter_coefficient_positive K degree
  have hT := treeCoefficient_positive
  unfold targetRowCoefficient
  positivity

theorem actual_target_overhead_bound (n : ℕ) (hn : 2 ≤ n) :
    ((8*n^2+44*n+41+(NLAPolynomialProductTreeRootExecution.treeClock 2 n+56)+3+
      (500*(n+1)^2+5):ℕ):ℝ) ≤ (treeCoefficient+1000)*((n:ℝ)+1)^3 := by
  let N := ((n:ℝ)+1)^3
  have hBase : (1:ℝ) ≤ (n:ℝ)+1 := by
    have h := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [h]
  have hOne : (1:ℝ) ≤ N := one_le_pow₀ hBase
  have hSquare : ((n:ℝ)+1)^2 ≤ N := pow_le_pow_right₀ hBase (by decide)
  have hNSquare : (n:ℝ)^2 ≤ N :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ) ≤ (n:ℝ)+1) 2).trans hSquare
  have hLinear : (n:ℝ) ≤ N := by
    have h := pow_le_pow_right₀ hBase (by decide : 1 ≤ 3)
    norm_num only [pow_one] at h
    linarith only [h]
  have hCube : (n:ℝ)^3 ≤ N :=
    pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ) ≤ (n:ℝ)+1) 3
  have hT := (target_tree_cubic n hn).trans
    (mul_le_mul_of_nonneg_left hCube (le_of_lt treeCoefficient_positive))
  change _ ≤ (treeCoefficient+1000)*N
  push_cast
  nlinarith only [hT,hOne,hSquare,hNSquare,hLinear]

theorem target_row_timeBudget_bound (s : MachineState) (K degree : ℕ)
    (hn : 2 ≤ s.indices 0) (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hDegree : 1 ≤ degree) (hFront : s.indices 31+1 ≤ K*(s.indices 0+1)^degree) :
    NLARootSeedTargetRowProgram.timeBudget s ≤ targetRowCoefficient K degree*
      ((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  let N := ((s.indices 0:ℝ)+1)^3
  let G := logBudget ((s.indices 0:ℝ)/s.registers 89)
  have hR := root_jitter_timeBudget_bound s K degree hn hd hu hDegree hFront
  have hO := actual_target_overhead_bound (s.indices 0) hn
  have hG : (1:ℝ) ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans
    (logBudget_ge_seven _ _ hn hd hu)
  have hGPow : (1:ℝ) ≤ G^12 := one_le_pow₀ hG
  have hT : 0 ≤ treeCoefficient+1000 := by
    have h := treeCoefficient_positive
    linarith only [h]
  have hLift := mul_le_mul_of_nonneg_left hGPow
    (mul_nonneg hT (by positivity : (0:ℝ) ≤ N))
  simp only [mul_one] at hLift
  unfold NLARootSeedTargetRowProgram.timeBudget NLARootSeedTargetPoleProgram.timeBudget
    targetRowCoefficient
  push_cast at hO ⊢
  change _ ≤ (rootJitterCoefficient K degree+treeCoefficient+1000)*N*G^12
  change NLARootSeedRootJitterProgram.timeBudget s ≤ rootJitterCoefficient K degree*N*G^12 at hR
  change _ ≤ (treeCoefficient+1000)*N at hO
  nlinarith only [hR,hO,hLift]

end NLARootSeedTargetRowRuntime
end
