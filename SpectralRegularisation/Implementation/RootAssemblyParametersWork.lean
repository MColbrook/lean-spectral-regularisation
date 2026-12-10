module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section

section

namespace NLARootAssemblyParameters

/-- The manuscript's ceiling in eq. `parameters`. -/
noncomputable def paperLog (n : ℕ) (δ : ℝ) : ℕ := ⌈Real.logb 2 (64 * n / δ)⌉₊

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2:ℝ)^k) = k := by
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

theorem paper_log_bounds {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/2) :
    9 ≤ paperLog n δ ∧ paperLog n δ + 17 ≤ 3 * paperLog n δ ∧
    64 * (n:ℝ) ≤ δ * 2 ^ paperLog n δ ∧
    (paperLog n δ : ℝ) ≤ 7 + Real.log ((n:ℝ)/δ) / Real.log 2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 64*(n:ℝ)/δ := by positivity
  have hbig : (2:ℝ)^8 < 64*n/δ := by apply (lt_div_iff₀ hδ).mpr; nlinarith
  have hlog := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) hbig
  rw [logb_two_pow] at hlog
  have h9 : 9 ≤ paperLog n δ := by
    apply Nat.add_one_le_ceil_iff.mpr
    exact_mod_cast hlog
  refine ⟨h9, by omega, ?_, ?_⟩
  · have hL := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_ceil (Real.logb 2 (64*(n:ℝ)/δ)))
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at hL
    simpa only [paperLog,mul_comm] using (div_le_iff₀ hδ).mp hL
  · have hc := Nat.ceil_lt_add_one (a := Real.logb 2 (64*(n:ℝ)/δ)) (by linarith only [hlog] : (0:ℝ) ≤ Real.logb 2 (64*(n:ℝ)/δ))
    have heq : Real.logb 2 (64*(n:ℝ)/δ) = 6 + Real.log ((n:ℝ)/δ) / Real.log 2 := by
      rw [mul_div_assoc,Real.logb_mul (by norm_num) (by positivity : (n:ℝ)/δ ≠ 0)]
      rw [show (64:ℝ) = 2^6 by norm_num,logb_two_pow]; rfl
    dsimp only [paperLog]
    linarith [heq]

/-- Scaling tolerance by 64 costs six logarithmic units per descent,
and smaller dimensions can only lower the ceiling. -/
theorem child_paper_log {n N j : ℕ} (hn : n ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    paperLog n (δ/64^j) ≤ paperLog N δ + 6*j := by
  by_cases hn0 : n = 0
  · subst n; simp [paperLog]
  have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hN : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hNp := hnpos.trans_le hN
  apply Nat.ceil_le.mpr
  have hi : 64*(n:ℝ)/(δ/64^j) ≤ (64*(N:ℝ)/δ) * ((2:ℝ)^6)^j := by
    norm_num
    have heq : 64*(n:ℝ)/(δ/64^j) = (64*n/δ) * 64^j := by field_simp
    rw [heq]; gcongr
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hi
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,logb_two_pow] at hlog
  have hc : Real.logb 2 (64*(N:ℝ)/δ) ≤ paperLog N δ := Nat.le_ceil _
  push_cast
  linarith only [hc,hlog]

theorem gap_enclosures (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| ∧ |z.re| + |z.im| ≤ 2*‖z‖ := by
  exact ⟨Complex.norm_le_abs_re_add_abs_im z,by linarith [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]⟩

theorem integer_sqrt_enclosure {ell : ℕ} (he : 0 < ell) :
    Real.sqrt ell ≤ (⌈Real.sqrt ell⌉₊ : ℕ) ∧ (⌈Real.sqrt ell⌉₊ : ℝ) ≤ 2 * Real.sqrt ell := by
  have hs : 1 ≤ Real.sqrt ell := by
    simpa using (Real.sqrt_le_sqrt (by exact_mod_cast he : (1:ℝ) ≤ ell))
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (ell:ℝ))]⟩

end NLARootAssemblyParameters
