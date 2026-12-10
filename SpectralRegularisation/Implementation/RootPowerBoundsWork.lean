module

public import SpectralRegularisation.Implementation.RootSquaringScheduleWork

@[expose] public section

noncomputable section
namespace NLARootPowerBounds
open NLARootSquaringSchedule

theorem rootPower_lt_twice_max (m : ℕ) : rootPower m < 2*max 1 (threshold m) := by
  by_cases hSmall : threshold m ≤ 1
  · simp only [rootPower,exponent,Nat.clog_of_right_le_one hSmall 2,pow_zero]
    omega
  · have hLarge : 1 < threshold m := by omega
    have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) hLarge
    have hPositive := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hLarge
    have hSucc : Nat.clog 2 (threshold m) = (Nat.clog 2 (threshold m)).pred+1 :=
      (Nat.succ_pred_eq_of_pos hPositive).symm
    rw [rootPower,exponent,hSucc,pow_succ,Nat.max_eq_right (by omega : 1 ≤ threshold m)]
    omega

/-- Exact numerical range used by the checked hull-array cost theorem. -/
theorem rootPower_range (m : ℕ) (hm : 0 < m) :
    2^38*m^3 ≤ rootPower m ∧ rootPower m < 2^39*m^3 := by
  refine ⟨threshold_le_rootPower m,?_⟩
  have hUpper := rootPower_lt_twice_max m
  rw [Nat.max_eq_right (threshold_positive m hm)] at hUpper
  calc
    rootPower m < 2*threshold m := hUpper
    _ = 2^39*m^3 := by
      unfold threshold
      rw [show (39 : ℕ) = 38+1 by decide,pow_succ]
      ring

theorem rootPower_least (m j : ℕ) (h : threshold m ≤ 2^j) :
    exponent m ≤ j ∧ rootPower m ≤ 2^j := by
  have he : exponent m ≤ j := NLANaturalCeilLog.clog_le_of_le_power _ _ h
  exact ⟨he,Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) he⟩

end NLARootPowerBounds
end
