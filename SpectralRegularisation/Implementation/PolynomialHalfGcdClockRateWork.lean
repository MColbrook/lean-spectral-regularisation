module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockTreeWork
public import SpectralRegularisation.Implementation.RecursionLevelBudgetWork

@[expose] public section

/-! Pure mass/height estimate for the closed natural HGCD clock recurrence.
Reuses only the public compiled NLARecursionLevelBudget interface (attributed
root-authored helper). Its proof bodies were not read by this author.
Local growth is still an explicit analysis hypothesis here, not a machine
execution or result oracle. A subsequent bound must instantiate it from Toom. -/

noncomputable section
namespace NLAPolynomialHalfGcdClockRate
open NLAPolynomialHalfGcdClockBounds NLAPolynomialHalfGcdClockTree
open scoped BigOperators

theorem cast_sup_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (bound : ℝ)
    (hBound : 0 ≤ bound) (h : ∀ i∈s,(f i:ℝ) ≤ bound) : ((s.sup f:ℕ):ℝ) ≤ bound := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h;simpa using hBound
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sup_insert,Nat.cast_max]
    exact max_le (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pair_rpow_le (a b P : ℕ) (hSum : a+b ≤ P) (p : ℝ) (hp : 1 ≤ p) :
    (a:ℝ)^p+(b:ℝ)^p ≤ (P:ℝ)^p := by
  let x : Fin 2 → ℝ := fun i => if i.val=0 then a else b
  have h := NLARecursionLevelBudget.sum_rpow_le_mass Finset.univ x (P:ℝ) p
    (by intro i hi;dsimp [x];split_ifs <;> positivity)
    (by simpa [Fin.sum_univ_two,x] using (show (a:ℝ)+(b:ℝ) ≤ P by exact_mod_cast hSum)) hp
  simpa [Fin.sum_univ_two,x] using h

theorem clockTree_one (radix B : ℕ) : clockTree radix B 1 = 304 := by
  norm_num [clockTree]

theorem clockTree_rate (radix B : ℕ) (p : ℝ) (hp : 1 ≤ p) (growth : ℕ → ℝ)
    (nonnegative : ∀ P,0 ≤ growth P) (monotone : Monotone growth)
    (localGrowth : ∀ P,0 < P → (nodeLocal radix B P:ℝ) ≤ growth P*(P:ℝ)^p) :
    ∀ P,(clockTree radix B P:ℝ) ≤ growth P*((Nat.clog 2 P:ℝ)+1)*(P:ℝ)^p := by
  intro P
  induction P using Nat.strong_induction_on with
  | h P smaller =>
    by_cases hz : P=0
    · subst P
      simp [clockTree_zero,Real.zero_rpow (by linarith : p ≠ 0)]
    by_cases hs : P≤1
    · have eq : P=1 := by omega
      subst P
      have base : (304:ℝ) ≤ (nodeLocal radix B 1:ℝ) := by
        exact_mod_cast (show 304 ≤ nodeLocal radix B 1 by unfold nodeLocal firstLocal;omega)
      simpa [clockTree_one] using base.trans (localGrowth 1 (by decide))
    have hP : 2 ≤ P := by omega
    have boundNonnegative : 0 ≤ growth P*(Nat.clog 2 P:ℝ)*(P:ℝ)^p := by
      exact mul_nonneg (mul_nonneg (nonnegative P) (by positivity)) (Real.rpow_nonneg (by positivity) _)
    have boundChild (a : ℕ) (ha : a<P) (haHalf : a≤P-P/2) :
        (clockTree radix B a:ℝ) ≤ growth P*(Nat.clog 2 P:ℝ)*(a:ℝ)^p := by
      have ih := smaller a ha
      have hc : (Nat.clog 2 a:ℝ)+1 ≤ (Nat.clog 2 P:ℝ) := by
        exact_mod_cast (NLARecursionLevelBudget.child_clog_decrease P a 0 hP haHalf (by omega)).1
      exact ih.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (monotone ha.le) hc (by positivity) (nonnegative P)) (Real.rpow_nonneg (by positivity) _))
    have supBound :
        (((Finset.range P).product (Finset.range P)).attach.sup (fun ab =>
          if ab.val.1≤P-P/2 ∧ ab.val.2≤P-P/2 ∧ ab.val.1+ab.val.2≤P then
            clockTree radix B ab.val.1+clockTree radix B ab.val.2 else 0):ℕ) ≤
          ⌊growth P*(Nat.clog 2 P:ℝ)*(P:ℝ)^p⌋₊ := by
      apply Finset.sup_le
      intro ab hab
      apply (Nat.le_floor_iff boundNonnegative).mpr
      split_ifs with hValid
      · obtain ⟨ha,hb⟩ := Finset.mem_product.mp ab.property
        have aBound := boundChild ab.val.1 (Finset.mem_range.mp ha) hValid.1
        have bBound := boundChild ab.val.2 (Finset.mem_range.mp hb) hValid.2.1
        have powers := pair_rpow_le ab.val.1 ab.val.2 P hValid.2.2 p hp
        push_cast
        calc
          _ ≤ growth P*(Nat.clog 2 P:ℝ)*(ab.val.1:ℝ)^p+growth P*(Nat.clog 2 P:ℝ)*(ab.val.2:ℝ)^p := add_le_add aBound bBound
          _ = growth P*(Nat.clog 2 P:ℝ)*((ab.val.1:ℝ)^p+(ab.val.2:ℝ)^p) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left powers (mul_nonneg (nonnegative P) (by positivity))
      · simpa using boundNonnegative
    have supCast := (Nat.cast_le (α := ℝ)).mpr supBound
    have supReal := supCast.trans (Nat.floor_le boundNonnegative)
    rw [clockTree]
    simp only [hz,hs,ite_false,Nat.cast_add]
    calc
      _ ≤ growth P*(P:ℝ)^p+growth P*(Nat.clog 2 P:ℝ)*(P:ℝ)^p := add_le_add (localGrowth P (by omega)) supReal
      _ = _ := by ring

end NLAPolynomialHalfGcdClockRate
end
