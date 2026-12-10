module

/- Pure recursion-clock bookkeeping, not an execution or total-time theorem.
Reuses Mathlib Real.rpow_add/rpow_le_rpow, finite sums and Nat.clog bounds
from pinned Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache2.0).
Actual node traces and local charged-clock hypotheses must be supplied separately. -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARecursionLevelBudget
open scoped BigOperators

theorem rpow_linear_factor (x p : ℝ) (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x^p=x*x^(p-1) := by
  by_cases hz : x=0
  · simp [hz,Real.zero_rpow (by linarith : p≠0)]
  · have hPositive : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    calc
      x^p=x^(1+(p-1)) := by congr 1;ring
      _=x*x^(p-1) := by rw [Real.rpow_add hPositive,Real.rpow_one]

theorem rpow_le_linear_mass (x P p : ℝ) (hx : 0 ≤ x) (hXP : x ≤ P) (hp : 1 ≤ p) :
    x^p ≤ x*P^(p-1) := by
  rw [rpow_linear_factor x p hx hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hXP (by linarith)) hx

theorem sum_rpow_le_mass {ι : Type*} (s : Finset ι) (x : ι → ℝ) (P p : ℝ)
    (hx : ∀ i∈s,0 ≤ x i) (hMass : ∑ i∈s,x i ≤ P) (hp : 1 ≤ p) :
    ∑ i∈s,(x i)^p ≤ P^p := by
  have hP : 0 ≤ P := (Finset.sum_nonneg hx).trans hMass
  have hEach (i : ι) (hi : i∈s) : x i ≤ P :=
    (Finset.single_le_sum hx hi).trans hMass
  calc
    ∑ i∈s,(x i)^p ≤ ∑ i∈s,x i*P^(p-1) :=
      Finset.sum_le_sum (fun i hi => rpow_le_linear_mass (x i) P p (hx i hi) (hEach i hi) hp)
    _=(∑ i∈s,x i)*P^(p-1) := by rw [Finset.sum_mul]
    _≤P*P^(p-1) := mul_le_mul_of_nonneg_right hMass (by positivity)
    _=P^p := (rpow_linear_factor P p hP hp).symm

theorem level_clock_bound {ι : Type*} (s : Finset ι) (size cost : ι → ℝ) (P p C L D : ℝ)
    (hSize : ∀ i∈s,1 ≤ size i) (hMass : ∑ i∈s,size i ≤ P) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hCost : ∀ i∈s,cost i ≤ C*L*(size i)^p+D) :
    ∑ i∈s,cost i ≤ C*L*P^p+D*P := by
  have hPower := sum_rpow_le_mass s size P p (fun i hi => (by norm_num : (0:ℝ) ≤ 1).trans (hSize i hi)) hMass hp
  have hCard : (s.card:ℝ) ≤ P := by
    calc
      (s.card:ℝ)=∑ i∈s,(1:ℝ) := by simp
      _≤∑ i∈s,size i := Finset.sum_le_sum hSize
      _≤P := hMass
  calc
    ∑ i∈s,cost i ≤ ∑ i∈s,(C*L*(size i)^p+D) := Finset.sum_le_sum hCost
    _=C*L*(∑ i∈s,(size i)^p)+D*(s.card:ℝ) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp [mul_comm]
    _≤C*L*P^p+D*P := add_le_add
      (mul_le_mul_of_nonneg_left hPower (mul_nonneg hC hL)) (mul_le_mul_of_nonneg_left hCard hD)

theorem depth_clock_bound (depth : ℕ) (cost : ℕ → ℝ) (bound : ℝ)
    (hCost : ∀ j<depth,cost j ≤ bound) :
    ∑ j∈Finset.range depth,cost j ≤ (depth:ℝ)*bound := by
  calc
    ∑ j∈Finset.range depth,cost j ≤ ∑ j∈Finset.range depth,bound :=
      Finset.sum_le_sum (fun j hj => hCost j (Finset.mem_range.mp hj))
    _=(depth:ℝ)*bound := by simp

theorem ceil_half_le_power (P h : ℕ) (hP : P ≤ 2^(h+1)) : P-P/2 ≤ 2^h := by
  rw [Nat.pow_succ] at hP
  omega

theorem half_clog_decrease (P : ℕ) (hP : 2 ≤ P) :
    Nat.clog 2 (P-P/2)+1 ≤ Nat.clog 2 P := by
  have hPositive := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < P)
  have hPow := Nat.le_pow_clog (by decide : 1 < 2) P
  have hEq : Nat.clog 2 P=(Nat.clog 2 P-1)+1 := by omega
  have hHalf : P-P/2 ≤ 2^(Nat.clog 2 P-1) :=
    ceil_half_le_power P (Nat.clog 2 P-1) (by simpa only [←hEq] using hPow)
  have hLog := Nat.clog_le_of_le_pow hHalf
  omega

theorem child_clog_decrease (P a b : ℕ) (hP : 2 ≤ P)
    (ha : a ≤ P-P/2) (hb : b ≤ P-P/2) :
    Nat.clog 2 a+1 ≤ Nat.clog 2 P ∧ Nat.clog 2 b+1 ≤ Nat.clog 2 P := by
  have hHalf := half_clog_decrease P hP
  have hA := Nat.clog_mono_right 2 ha
  have hB := Nat.clog_mono_right 2 hb
  omega

end NLARecursionLevelBudget
end
