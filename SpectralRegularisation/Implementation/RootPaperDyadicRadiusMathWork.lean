module

public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section

/-! Least halving count for a positive squared-radius threshold. The
reviewed real dyadic-count ceiling supplies only the Archimedean existence
argument; no noncomputable count is a machine input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPaperDyadicRadius

theorem exists_halving_bound (x : ℝ) (hx : 0 < x) :
    ∃ k : ℕ,((1/2:ℝ)^k)^2 ≤ x := by
  let k:=NLARootRealDyadicCount.ceiling (1/x)
  have hCeil : 1/x ≤ (2:ℝ)^k:=NLARootRealDyadicCount.ceiling_spec (1/x)
  have hPow : 0 < (2:ℝ)^k:=pow_pos (by norm_num) k
  have hHalf : (1/2:ℝ)^k=1/(2:ℝ)^k := by simp [one_div,inv_pow]
  have hSmall : (1/2:ℝ)^k ≤ x := by
    rw [hHalf]
    apply (div_le_iff₀ hPow).2
    have h: (1:ℝ) ≤ (2:ℝ)^k*x:=(div_le_iff₀ hx).1 hCeil
    nlinarith only [h]
  have hOne : (1/2:ℝ)^k ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨k,(sq_le (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k) hOne).trans hSmall⟩

def halvingCount (x : ℝ) : ℕ :=
  if h : 0 < x then Nat.find (exists_halving_bound x h) else 0

theorem halvingCount_spec (x : ℝ) (hx : 0 < x) :
    ((1/2:ℝ)^(halvingCount x))^2 ≤ x := by
  classical
  simpa only [halvingCount,dif_pos hx] using Nat.find_spec (exists_halving_bound x hx)

theorem halvingCount_min (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : k < halvingCount x) :
    x < ((1/2:ℝ)^k)^2 := by
  classical
  have hk' : k < Nat.find (exists_halving_bound x hx) := by
    simpa only [halvingCount,dif_pos hx] using hk
  exact lt_of_not_ge (Nat.find_min (exists_halving_bound x hx) hk')

theorem halvingCount_positive (x : ℝ) (hx : 0 < x) (hu : x < 1) : 0 < halvingCount x := by
  have h:=halvingCount_spec x hx
  by_contra hn
  have hz : halvingCount x=0 := by omega
  simp only [hz,pow_zero,one_pow] at h
  exact (not_le_of_gt hu) h

theorem radius_as_zpow (k : ℕ) : (1/2:ℝ)^k=(2:ℝ)^(-(k:ℤ)) := by
  simp [zpow_neg,zpow_natCast,one_div,inv_pow]

theorem halvingCount_next_failure (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    x < (2*(1/2:ℝ)^(halvingCount x))^2 := by
  have hPositive:=halvingCount_positive x hx hu
  cases hk : halvingCount x with
  | zero => omega
  | succ k =>
    have h:=halvingCount_min x hx k (by omega)
    rw [pow_succ]
    convert h using 1 <;> ring

theorem halvingCount_largest_dyadic (x : ℝ) (hx : 0 < x) (hu : x < 1)
    (j : ℤ) (hj : ((2:ℝ)^j)^2 ≤ x) : (2:ℝ)^j ≤ (1/2:ℝ)^(halvingCount x) := by
  cases j with
  | ofNat a =>
    have hOne : (1:ℝ) ≤ (2:ℝ)^a:=one_le_pow₀ (by norm_num)
    have hSq : (1:ℝ) ≤ ((2:ℝ)^a)^2:=by nlinarith only [hOne]
    have hA : ((2:ℝ)^a)^2 ≤ x := by simpa using hj
    exact False.elim ((not_le_of_gt hu) (hSq.trans hA))
  | negSucc a =>
    have hPower : (2:ℝ)^(Int.negSucc a)=(1/2:ℝ)^(a+1) := by
      simp [zpow_negSucc,one_div,inv_pow]
    rw [hPower] at hj ⊢
    by_cases hk : halvingCount x ≤ a+1
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    · have h:=halvingCount_min x hx (a+1) (by omega)
      exact False.elim ((not_lt_of_ge hj) h)

theorem count_le_of_radius_lower (x : ℝ) (N : ℕ)
    (hLower : (1/2:ℝ)^N ≤ (1/2:ℝ)^(halvingCount x)) : halvingCount x ≤ N := by
  by_contra hNot
  have hStep : N+1 ≤ halvingCount x:=by omega
  have hPower : (1/2:ℝ)^(halvingCount x) ≤ (1/2:ℝ)^(N+1):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hStep
  have hPositive : (0:ℝ) < (1/2:ℝ)^N:=pow_pos (by norm_num) N
  rw [pow_succ] at hPower
  nlinarith only [hLower,hPower,hPositive]

end NLARootPaperDyadicRadius
end
