module

public import SpectralRegularisation.Implementation.RootSeedRealPrecisionExecutionWork
public import SpectralRegularisation.Implementation.RootGlobalExponentBudgetWork

@[expose] public section

/-! The actual real-input precision counter is logarithmic in n/delta.
No logarithm or real-to-index instruction is added: logBudget is a proof
bound for the already executed comparison/increment loop. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalLog
open DeterministicSpectralRegularisation NLARootSeedRealPrecisionExecution
  NLARootGlobalExponentBudget

theorem ratio_ge_one (n : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    (1:ℝ) ≤ (n:ℝ)/delta := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ hd).mpr (by nlinarith only [hnR,hu])

theorem counter_le_logBudget (n : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    (NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta):ℝ) ≤ logBudget ((n:ℝ)/delta) := by
  have hRatio := ratio_ge_one n delta hn hd hu
  have hPositive : (0:ℝ) < (n:ℝ)/delta := lt_of_lt_of_le zero_lt_one hRatio
  have hInput : (1:ℝ) ≤ 64*(n:ℝ)/delta := by
    have he : 64*(n:ℝ)/delta=64*((n:ℝ)/delta) := by ring
    rw [he]
    nlinarith only [hRatio]
  have h := NLARootRealDyadicCount.ceiling_log_bound (64*(n:ℝ)/delta) hInput
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog64 : Real.log (64:ℝ)=6*Real.log 2 := by
    rw [show (64:ℝ)=(2:ℝ)^6 by norm_num,Real.log_pow]
    norm_num
  have hLog : Real.log (64*(n:ℝ)/delta)=6*Real.log 2+Real.log ((n:ℝ)/delta) := by
    rw [show 64*(n:ℝ)/delta=64*((n:ℝ)/delta) by ring,
      Real.log_mul (by norm_num : (64:ℝ)≠0) (ne_of_gt hPositive),hLog64]
  rw [hLog] at h
  have he : (6*Real.log 2+Real.log ((n:ℝ)/delta))/Real.log 2+1=logBudget ((n:ℝ)/delta) := by
    unfold logBudget
    field_simp [ne_of_gt hTwo] <;> ring
  exact h.trans_eq he

theorem actual_countLevel_le (s : MachineState) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1) :
    (countLevel s:ℝ) ≤ logBudget ((s.indices 0:ℝ)/s.registers 89) := by
  have h := counter_le_logBudget (s.indices 0) (s.registers 89) hn hd hu
  simpa only [countLevel,countInput,mul_comm (s.indices 0:ℝ) 64] using h

theorem logBudget_ge_seven (n : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    (7:ℝ) ≤ logBudget ((n:ℝ)/delta) := by
  have hLog := Real.log_nonneg (ratio_ge_one n delta hn hd hu)
  have hTwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := div_nonneg hLog hTwo.le
  unfold logBudget
  linarith only [h]

theorem precision_clock_bound (s : MachineState) (hn : 2 ≤ s.indices 0)
    (hd : 0 < s.registers 89) (hu : s.registers 89 ≤ 1) :
    ((3*countLevel s+23:ℕ):ℝ) ≤ 7*logBudget ((s.indices 0:ℝ)/s.registers 89) := by
  have h := actual_countLevel_le s hn hd hu
  have hG := logBudget_ge_seven (s.indices 0) (s.registers 89) hn hd hu
  push_cast
  linarith only [h,hG]

end NLARootSeedOriginalLog
end
