module

public import SpectralRegularisation.Implementation.PositiveRootBisectionWork
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section

namespace NLADyadicRootBracket

open NLAPositiveRootBisection

/-- Factors produced by repeated field squaring, rather than root extraction. -/
def dyadicFactor (k : ℕ) : ℝ := (1/2 : ℝ)^(2^k)

theorem dyadicFactor_positive (k : ℕ) : 0 < dyadicFactor k := pow_pos (by norm_num) _

theorem dyadicFactor_lt_one (k : ℕ) : dyadicFactor k < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))

theorem dyadicFactor_succ (k : ℕ) : dyadicFactor (k+1) = dyadicFactor k ^ 2 := by
  rw [dyadicFactor,dyadicFactor,Nat.pow_succ,pow_mul]

theorem dyadicFactor_succ_le (k : ℕ) : dyadicFactor (k+1) ≤ dyadicFactor k := by
  rw [dyadicFactor_succ]
  exact sq_le (dyadicFactor_positive k).le (dyadicFactor_lt_one k).le

/-- Depth ceil(log2(B+6)) is enough even for an estimate just above2^-B.
    The depth will be computed by the separate actual natural-index kernel. -/
theorem coarse_factor_bound (B : ℕ) :
    64*dyadicFactor (Nat.clog 2 (B+6)) ≤ (1/2 : ℝ)^B := by
  have hK : B+6 ≤ 2^(Nat.clog 2 (B+6)) := Nat.le_pow_clog (by decide) _
  have hPower := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) hK
  calc
    64*dyadicFactor (Nat.clog 2 (B+6)) ≤ 64*(1/2 : ℝ)^(B+6) :=
      mul_le_mul_of_nonneg_left hPower (by norm_num)
    _ = (1/2 : ℝ)^B := by norm_num [pow_add] <;> ring

def greedyStep (r f u : ℝ) : ℝ := by
  classical
  exact if r ≤ u*f then u*f else u

theorem greedyStep_bracket (r f u : ℝ) (hLower : u*f^2 < r) (hUpper : r ≤ u) :
    greedyStep r f u * f < r ∧ r ≤ greedyStep r f u := by
  by_cases h : r ≤ u*f
  · rw [greedyStep,if_pos h]
    exact ⟨by simpa [pow_two,mul_assoc] using hLower,h⟩
  · rw [greedyStep,if_neg h]
    exact ⟨lt_of_not_ge h,hUpper⟩

def descendUpper (r : ℝ) : ℕ → ℝ → ℝ
  | 0,u => greedyStep r (dyadicFactor 0) u
  | k+1,u => descendUpper r k (greedyStep r (dyadicFactor (k+1)) u)

theorem descendUpper_bracket (r : ℝ) (k : ℕ) (u : ℝ)
    (hLower : u*dyadicFactor (k+1) < r) (hUpper : r ≤ u) :
    descendUpper r k u / 2 < r ∧ r ≤ descendUpper r k u := by
  induction k generalizing u with
  | zero =>
    have h := greedyStep_bracket r (dyadicFactor 0) u
      (by simpa only [dyadicFactor_succ] using hLower) hUpper
    simpa [descendUpper,dyadicFactor,div_eq_mul_inv] using h
  | succ k ih =>
    have h := greedyStep_bracket r (dyadicFactor (k+1)) u
      (by simpa only [dyadicFactor_succ] using hLower) hUpper
    exact ih _ h.1 h.2

theorem greedyStep_dyadic (r : ℝ) (j k : ℕ) :
    ∃ j', greedyStep r (dyadicFactor k) (64*(1/2 : ℝ)^j) = 64*(1/2 : ℝ)^j' := by
  by_cases h : r ≤ (64*(1/2 : ℝ)^j)*dyadicFactor k
  · refine ⟨j+2^k,?_⟩
    rw [greedyStep,if_pos h,dyadicFactor,pow_add]
    ring
  · exact ⟨j,by rw [greedyStep,if_neg h]⟩

theorem descendUpper_dyadic (r : ℝ) (k j : ℕ) :
    ∃ j', descendUpper r k (64*(1/2 : ℝ)^j) = 64*(1/2 : ℝ)^j' := by
  induction k generalizing j with
  | zero => exact greedyStep_dyadic r j 0
  | succ k ih =>
    obtain ⟨j',hj⟩ := greedyStep_dyadic r j (k+1)
    rw [descendUpper,hj]
    exact ih j'

def coarseBinUpper (r : ℝ) (B : ℕ) : ℝ := descendUpper r (Nat.clog 2 (B+6)) 64

/-- The target is an analysis parameter. A machine client must implement each
    greedy test by A≤candidate^p, using r^p=A and positive compared values. -/
theorem coarseBin_certificate (r : ℝ) (B : ℕ) (hSmall : (1/2 : ℝ)^B < r) (hLarge : r ≤ 64) :
    ∃ j : ℕ, coarseBinUpper r B = 64*(1/2 : ℝ)^j ∧
      coarseBinUpper r B / 2 < r ∧ r ≤ coarseBinUpper r B ∧ coarseBinUpper r B ≤ 64 := by
  let K := Nat.clog 2 (B+6)
  have hFirst : 64*dyadicFactor (K+1) < r :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (dyadicFactor_succ_le K) (by norm_num)).trans
      (coarse_factor_bound B)) hSmall
  have hBracket := descendUpper_bracket r K 64 hFirst hLarge
  obtain ⟨j,hj⟩ := descendUpper_dyadic r K 0
  have hEq : coarseBinUpper r B = 64*(1/2 : ℝ)^j := by simpa [coarseBinUpper,K] using hj
  refine ⟨j,hEq,hBracket.1,hBracket.2,?_⟩
  rw [hEq]
  have hPow : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem dyadic_discrete_gap (i j : ℕ)
    (h : 64*(1/2 : ℝ)^i < 64*(1/2 : ℝ)^j) :
    64*(1/2 : ℝ)^i ≤ (64*(1/2 : ℝ)^j)/2 := by
  have hji : j < i := by
    by_contra hn
    have hij : i ≤ j := by omega
    have hPow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1) hij
    nlinarith
  have hPow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) (Nat.succ_le_of_lt hji)
  have hMul := mul_le_mul_of_nonneg_left hPow (by norm_num : (0 : ℝ) ≤ 64)
  simpa [pow_succ,div_eq_mul_inv,mul_assoc] using hMul

theorem coarseBin_monotone (r s : ℝ) (B : ℕ) (hrs : r ≤ s)
    (hSmall : (1/2 : ℝ)^B < r) (hLarge : s ≤ 64) : coarseBinUpper r B ≤ coarseBinUpper s B := by
  obtain ⟨i,hi,hLowerR,hUpperR,hCapR⟩ := coarseBin_certificate r B hSmall (hrs.trans hLarge)
  obtain ⟨j,hj,hLowerS,hUpperS,hCapS⟩ := coarseBin_certificate s B (hSmall.trans_le hrs) hLarge
  by_contra hn
  have hStrict : coarseBinUpper s B < coarseBinUpper r B := lt_of_not_ge hn
  rw [hi,hj] at hStrict
  have hGap := dyadic_discrete_gap j i hStrict
  rw [← hi,← hj] at hGap
  linarith

theorem common_grid_endpoints_monotone (r s : ℝ) (B K : ℕ) (hrs : r ≤ s)
    (hSmall : (1/2 : ℝ)^B < r) (hLarge : s ≤ 64) :
    (bisectPoint r K (coarseBinUpper r B / 2) (coarseBinUpper r B)).1 ≤
        (bisectPoint s K (coarseBinUpper s B / 2) (coarseBinUpper s B)).1 ∧
      (bisectPoint r K (coarseBinUpper r B / 2) (coarseBinUpper r B)).2 ≤
        (bisectPoint s K (coarseBinUpper s B / 2) (coarseBinUpper s B)).2 := by
  obtain ⟨i,hi,hLowerR,hUpperR,hCapR⟩ := coarseBin_certificate r B hSmall (hrs.trans hLarge)
  obtain ⟨j,hj,hLowerS,hUpperS,hCapS⟩ := coarseBin_certificate s B (hSmall.trans_le hrs) hLarge
  have hr : 0 < r := (pow_pos (by norm_num : (0 : ℝ) < 1/2) B).trans hSmall
  have hUPos : 0 < coarseBinUpper r B := hr.trans_le hUpperR
  have hVPos : 0 < coarseBinUpper s B := (hr.trans_le hrs).trans_le hUpperS
  have hUV := coarseBin_monotone r s B hrs hSmall hLarge
  by_cases hEq : coarseBinUpper r B = coarseBinUpper s B
  · rw [hEq]
    exact bisectPoint_monotone r s hrs K _ _ (by linarith)
  · have hStrict : coarseBinUpper r B < coarseBinUpper s B := lt_of_le_of_ne hUV hEq
    rw [hi,hj] at hStrict
    have hGap := dyadic_discrete_gap i j hStrict
    rw [← hi,← hj] at hGap
    have hLeft := bisectPoint_range r K (coarseBinUpper r B/2) (coarseBinUpper r B) (by linarith)
    have hRight := bisectPoint_range s K (coarseBinUpper s B/2) (coarseBinUpper s B) (by linarith)
    exact ⟨(hLeft.2.1.trans hLeft.2.2).trans (hGap.trans hRight.1),
      hLeft.2.2.trans (hGap.trans (hRight.1.trans hRight.2.1))⟩

end NLADyadicRootBracket

end
