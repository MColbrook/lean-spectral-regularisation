module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialFastPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ActualTrial
open NLAUniformThinProductRuntime
theorem paper_trial_price (q w:ℕ) (p:ℝ) (hq:2≤q) (rank:q*q≤w) (gap:(w:ℝ)<(q:ℝ)^p) :
    ∃ ω K:ℝ, 2<ω ∧ ω<p ∧ 0<K ∧ ∀ n r l k:ℕ, l≤n → r≤k+1 → l≤k+1 →
    (trialClock q w n r l:ℝ)≤K*sizeWeight n (k+1) ω+
      18*(n:ℝ)^2+240*(n+1:ℕ)*(k+2:ℕ)^2 := by
  obtain ⟨ω,omega2,below,C,pos,squares⟩:=NLAFastGramInverseRuntime.exists_matrix_clock_exponent q w p hq rank gap
  obtain ⟨K,kpos,fast⟩:=trial_fast_clock omega2 pos squares
  refine ⟨ω,K,omega2,below,kpos,?_⟩
  intro n r l k ln rk lk
  have price:=trial_other_clock q w n r l k rk lk
  have castPrice: (trialClock q w n r l:ℝ) ≤ (trialFastClock q w n l:ℝ)+18*(n:ℝ)^2+240*(n+1:ℕ)*(k+2:ℕ)^2 := by
    exact_mod_cast (by simpa only [pow_two] using price)
  have mono : sizeWeight n l ω ≤ sizeWeight n (k+1) ω := by
    unfold sizeWeight
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    exact_mod_cast (max_le_max_left 1 lk)
  linarith only [castPrice,(fast n l ln).trans (mul_le_mul_of_nonneg_left mono kpos.le)]
end NLARootBatch.ActualTrial
end
