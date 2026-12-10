module

public import SpectralRegularisation.Implementation.RootSeedTargetRowRuntimeWork
public import SpectralRegularisation.Implementation.RootSeedPrefixFrontierWork

@[expose] public section

/-! Cubic/polylogarithmic bound for the complete executed seed prefix.
The input-pointer profile is the one supplied by the literal Main prelude.
The coefficient implementation parameters and its positive cubic constant
are fixed before every runtime input. No execution or cost oracle is added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixRuntime
open DeterministicSpectralRegularisation NLARootSeedPrefixProgram
  NLARootSeedPrefixFrontier NLARootSeedTargetRowRuntime
  NLARootSeedOriginalLog NLARootGlobalExponentBudget

def prefixCoefficient (q R : ℕ) (C : ℝ) : ℝ :=
  C+targetRowCoefficient (coefficientCap q R+1) 2+1500

theorem prefix_coefficient_positive (q R : ℕ) (C : ℝ) (hC : 0 < C) :
    0 < prefixCoefficient q R C := by
  have h := target_row_coefficient_positive (coefficientCap q R+1) 2
  unfold prefixCoefficient
  positivity

theorem budget_input_frontier (q R : ℕ) (s : MachineState)
    (hPointer : s.indices 15 ≤ (s.indices 0+1)^2) :
    (budgetInput q R s).indices 31+1 ≤
      (coefficientCap q R+1)*((budgetInput q R s).indices 0+1)^2 := by
  have h := coefficient_frontier_profile q R s hPointer
  have hOne : 1 ≤ (s.indices 0+1)^2 := Nat.one_le_pow 2 _ (by omega)
  simp only [budgetInput,Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠31)]
  nlinarith only [h,hOne]

theorem actual_target_budget_bound (q R : ℕ) (s : MachineState)
    (hn : 2 ≤ s.indices 0) (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hPointer : s.indices 15 ≤ (s.indices 0+1)^2) :
    NLARootSeedTargetRowProgram.timeBudget (budgetInput q R s) ≤
      targetRowCoefficient (coefficientCap q R+1) 2*
        ((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  have hN : (budgetInput q R s).indices 0=s.indices 0 := by simp [budgetInput]
  have hD : (budgetInput q R s).registers 89=s.registers 89 := rfl
  have h := target_row_timeBudget_bound (budgetInput q R s) (coefficientCap q R+1) 2
    (by simpa only [hN] using hn) (by simpa only [hD] using hd)
    (by simpa only [hD] using hu) (by decide) (budget_input_frontier q R s hPointer)
  simpa only [hN,hD] using h

theorem prefix_timeBudget_bound (q R : ℕ) (C : ℝ) (s : MachineState)
    (hC : 0 < C) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1)
    (hPointer : s.indices 15 ≤ (s.indices 0+1)^2) :
    timeBudget q R C s ≤ prefixCoefficient q R C*
      ((s.indices 0:ℝ)+1)^3*(logBudget ((s.indices 0:ℝ)/s.registers 89))^12 := by
  let N := ((s.indices 0:ℝ)+1)^3
  let G := logBudget ((s.indices 0:ℝ)/s.registers 89)
  have hTarget := actual_target_budget_bound q R s hn hd hu hPointer
  have hBase : (1:ℝ) ≤ (s.indices 0:ℝ)+1 := by
    have h := (Nat.cast_nonneg (s.indices 0) : (0:ℝ) ≤ s.indices 0)
    linarith only [h]
  have hOne : (1:ℝ) ≤ N := one_le_pow₀ hBase
  have hSquare : ((s.indices 0:ℝ)+1)^2 ≤ N := pow_le_pow_right₀ hBase (by decide)
  have hG : (1:ℝ) ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans
    (logBudget_ge_seven _ _ hn hd hu)
  have hPow : (1:ℝ) ≤ G^12 := one_le_pow₀ hG
  have hCost := mul_le_mul_of_nonneg_left hPow
    (mul_nonneg (le_of_lt hC) (by positivity : (0:ℝ) ≤ N))
  have hRest := mul_le_mul_of_nonneg_left hPow (by positivity : (0:ℝ) ≤ 1500*N)
  simp only [mul_one] at hCost hRest
  change NLARootSeedTargetRowProgram.timeBudget (budgetInput q R s) ≤
    targetRowCoefficient (coefficientCap q R+1) 2*N*G^12 at hTarget
  unfold timeBudget prefixCoefficient
  push_cast
  change C*N+NLARootSeedTargetRowProgram.timeBudget (budgetInput q R s)+
    (1200*N+200*((s.indices 0:ℝ)+1)^2+5) ≤
      (C+targetRowCoefficient (coefficientCap q R+1) 2+1500)*N*G^12
  nlinarith only [hTarget,hCost,hRest,hSquare,hOne]

end NLARootSeedPrefixRuntime
end
