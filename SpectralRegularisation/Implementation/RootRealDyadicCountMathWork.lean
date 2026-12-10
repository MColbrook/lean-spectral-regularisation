module

public import SpectralRegularisation

@[expose] public section

/-! Canonical base-two ceiling for a real input, used only in specifications.
The next module computes this count by real comparison and ordinary
natural-register increment; no real-to-index instruction is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRealDyadicCount

theorem nat_le_two_pow (p : ℕ) : (p:ℝ) ≤ (2:ℝ)^p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    have hp : (1:ℝ) ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    nlinarith

theorem exists_power_bound (x : ℝ) : ∃ p : ℕ, x ≤ (2:ℝ)^p := by
  obtain ⟨p,hp⟩ := exists_nat_ge x
  exact ⟨p,hp.trans (nat_le_two_pow p)⟩

def ceiling (x : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_power_bound x)

theorem ceiling_spec (x : ℝ) : x ≤ (2:ℝ)^(ceiling x) := by
  classical
  exact Nat.find_spec (exists_power_bound x)

theorem ceiling_min (x : ℝ) (p : ℕ) (hp : p < ceiling x) :
    (2:ℝ)^p < x := by
  classical
  exact lt_of_not_ge (Nat.find_min (exists_power_bound x) hp)

theorem ceiling_le_iff (x : ℝ) (p : ℕ) :
    ceiling x ≤ p ↔ x ≤ (2:ℝ)^p := by
  classical
  constructor
  · intro hp
    apply (ceiling_spec x).trans
    gcongr
    norm_num
  · intro hp
    exact Nat.find_min' (exists_power_bound x) hp

theorem ceiling_log_bound (x : ℝ) (hx : 1 ≤ x) :
    (ceiling x:ℝ) ≤ Real.log x/Real.log 2+1 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  cases hk : ceiling x with
  | zero =>
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hquot : 0 ≤ Real.log x/Real.log 2 := div_nonneg hlog htwo.le
    simp only [Nat.cast_zero]
    linarith
  | succ k =>
    have hmin : (2:ℝ)^k < x := ceiling_min x k (by rw [hk]; omega)
    have hp : 0 < (2:ℝ)^k := by positivity
    have hl := Real.log_lt_log hp hmin
    rw [Real.log_pow] at hl
    have hquot : (k:ℝ) < Real.log x/Real.log 2 :=
      (lt_div_iff₀ htwo).mpr (by nlinarith [hl])
    rw [Nat.cast_succ]
    linarith

end NLARootRealDyadicCount
end
