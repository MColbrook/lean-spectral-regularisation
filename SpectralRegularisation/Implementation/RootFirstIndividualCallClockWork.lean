module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallDataWork

@[expose] public section

/-! Absorb only the actually charged direction kernel/header/transfers.
The existing normalization overhead and natural-log conversion are reused
with attribution. No caller-supplied clock certificate closes the endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open NLARootCubicMainLogRate

theorem direction_overhead (n : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0<delta) (hu : delta ≤ 1) :
    20000*((n:ℝ)+1)^2+12 ≤ mainLogCoefficient 21042 12*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  have h:=NLARootSeedNormalizedClock.normalization_overhead n delta hn hd hu
  have hm:=mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 21)
  have hFirst : 20000*((n:ℝ)+1)^2+12 ≤ 21*(1000*((n:ℝ)+1)^2+2) := by nlinarith only [sq_nonneg ((n:ℝ)+1)]
  have hScale : 21*(1002*((n:ℝ)+1)^3*(NLARootGlobalExponentBudget.logBudget ((n:ℝ)/delta))^12)=
      21042*((n:ℝ)+1)^3*(NLARootGlobalExponentBudget.logBudget ((n:ℝ)/delta))^12 := by ring
  exact ((hFirst.trans hm).trans_eq hScale).trans (cubic_log_conversion 21042 12 n delta (by norm_num) hn hd hu)

theorem combined_clock (K : ℝ) (n a d : ℕ) (delta : ℝ)
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta ≤ 1)
    (ha : (a:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12)
    (hdClock : d ≤ 20000*(n+1)^2+10) :
    ((a+1+(d+1+0):ℕ):ℝ) ≤ (K+mainLogCoefficient 21042 12)*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  have hdR : (d:ℝ) ≤ 20000*((n:ℝ)+1)^2+10 := by exact_mod_cast hdClock
  have hOver:=direction_overhead n delta hn hd hu
  push_cast
  nlinarith only [ha,hdR,hOver]

end NLARootFirstIndividualCall
end

