module

public import SpectralRegularisation.Implementation.RootSeedRootBudgetWork
public import SpectralRegularisation.Implementation.RootSeedArenaLogWork

@[expose] public section

/-! Cubic/polylogarithmic bound for the actual seed root-and-jitter budget.
The only remaining allocation obligation is a fixed polynomial bound on
the executed coefficient frontier; there is no cost or execution oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRootRuntimeProfile
open DeterministicSpectralRegularisation NLARootSeedRealPrecisionExecution
  NLARootSeedOriginalLog NLARootSeedTriangularSubstitutionDyadic
  NLARootGlobalExponentBudget NLARootSeedRootBudget NLARootSeedArenaLog

def rootJitterCoefficient (K degree : ℕ) : ℝ := rootBudgetCoefficient (K+144+2*degree)+2000

theorem root_jitter_coefficient_positive (K degree : ℕ) : 0 < rootJitterCoefficient K degree := by
  have h := root_budget_coefficient_positive (K+144+2*degree)
  unfold rootJitterCoefficient
  positivity

theorem actual_root_budget_polynomial_front (s : MachineState) (K degree : ℕ)
    (hn : 2 ≤ s.indices 0) (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hDegree : 1 ≤ degree) (hFront : s.indices 31+1 ≤ K*(s.indices 0+1)^degree) :
    NLARootSeedRootJitterProgram.rootBudget s ≤ rootBudgetCoefficient (K+144+2*degree)*
      ((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  have hCover : 64*(s.indices 0:ℝ)/s.registers 89 ≤ (2:ℝ)^(countLevel s) := by
    have h := NLARootRealDyadicCount.ceiling_spec (countInput s)
    simpa only [countLevel,countInput,mul_comm (s.indices 0:ℝ) 64] using h
  have hL := cover_level_positive (s.indices 0) (countLevel s) (s.registers 89) hn hd hu hCover
  have hN : s.indices 0 ≤ 2^(countLevel s) := by
    exact_mod_cast cover_dimension (s.indices 0) (countLevel s) (s.registers 89) hd hu hCover
  exact actual_root_budget_bound s (K+144+2*degree) hn hd hu
    (preparation_frontier_power _ _ _ _ _ hL hN hDegree hFront)

theorem control_clock_bound (s : MachineState) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1) :
    ((3*countLevel s+23+(13*Nat.clog 2 (NLARootSeedRootJitterProgram.jitterExponent s+1)+21)+3:ℕ):ℝ) ≤
      2000*((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  let G := logBudget ((s.indices 0:ℝ)/s.registers 89)
  let N := ((s.indices 0:ℝ)+1)^3
  have hG : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans
    (logBudget_ge_seven _ _ hn hd hu)
  have hL : (countLevel s:ℝ) ≤ G := actual_countLevel_le s hn hd hu
  have hNBase : (1:ℝ) ≤ (s.indices 0:ℝ)+1 := by
    have h := (Nat.cast_nonneg (s.indices 0) : (0:ℝ) ≤ s.indices 0)
    linarith only [h]
  have hN : (1:ℝ) ≤ N := one_le_pow₀ hNBase
  have hSquare : (s.indices 0:ℝ)^2 ≤ N :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (s.indices 0:ℝ) ≤ (s.indices 0:ℝ)+1) 2).trans
      (pow_le_pow_right₀ hNBase (by decide))
  have hPlus : (countLevel s:ℝ)+1 ≤ 2*G := by linarith only [hL,hG]
  have hProd := mul_le_mul hSquare hPlus (by positivity)
    (by linarith only [hN] : (0:ℝ) ≤ N)
  have hExponent : (NLARootSeedRootJitterProgram.jitterExponent s:ℝ) ≤ 128*N*G := by
    unfold NLARootSeedRootJitterProgram.jitterExponent
    push_cast
    nlinarith only [hProd]
  have hLog : (Nat.clog 2 (NLARootSeedRootJitterProgram.jitterExponent s+1):ℝ) ≤
      (NLARootSeedRootJitterProgram.jitterExponent s:ℝ)+1 := by
    exact_mod_cast NLARootSeedTargetTreeClock.tree_depth_le_dimension (NLARootSeedRootJitterProgram.jitterExponent s+1)
  have hNG : G ≤ N*G := by
    have h := mul_le_mul_of_nonneg_right hN (by linarith only [hG] : (0:ℝ) ≤ G)
    simpa only [one_mul] using h
  have hNGOne : (1:ℝ) ≤ N*G := hG.trans hNG
  have hGPow : G ≤ G^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 12)
  have hGrow := mul_le_mul_of_nonneg_left hGPow (by linarith only [hN] : (0:ℝ) ≤ N)
  push_cast
  change _ ≤ 2000*N*G^12
  nlinarith only [hL,hExponent,hLog,hNG,hNGOne,hGrow]

theorem root_jitter_timeBudget_bound (s : MachineState) (K degree : ℕ)
    (hn : 2 ≤ s.indices 0) (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hDegree : 1 ≤ degree) (hFront : s.indices 31+1 ≤ K*(s.indices 0+1)^degree) :
    NLARootSeedRootJitterProgram.timeBudget s ≤ rootJitterCoefficient K degree*
      ((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  have hR := actual_root_budget_polynomial_front s K degree hn hd hu hDegree hFront
  have hC := control_clock_bound s hn hd hu
  unfold NLARootSeedRootJitterProgram.timeBudget rootJitterCoefficient
  nlinarith only [hR,hC]

end NLARootSeedRootRuntimeProfile
end
