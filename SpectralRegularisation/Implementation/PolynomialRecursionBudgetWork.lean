module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Discrete size and arena-potential facts for the two actual HGCD children.
No machine execution, recursive trace or global allocation bound is assumed
to follow merely from defining a budget. These lemmas support its induction. -/

namespace NLAPolynomialRecursionBudget

theorem first_child_size (P : ℕ) (hP : 2 ≤ P) :
    P-P/2 = (P+1)/2 ∧ 0 < P-P/2 ∧ P-P/2 < P := by
  omega

theorem second_child_sizes (P d : ℕ) (hP : 2 ≤ P)
    (hLower : P/2 ≤ d) (hUpper : d < P/2+(P-P/2)/2) :
    let a := P-P/2
    let shift := 2*(P/2)-d
    let b := d-shift+1
    0 < shift ∧ 0 < b ∧ b < a ∧ a+b ≤ P ∧ a < P ∧ b < P := by
  dsimp only
  omega

theorem children_square_budget (P a b : ℕ) (ha : a < P) (hb : b < P)
    (hSum : a+b ≤ P) : a^2+b^2+P ≤ P^2 := by
  have hP : 1 ≤ P := by omega
  have hpa : a ≤ P-1 := by omega
  have hpb : b ≤ P-1 := by omega
  have hA := Nat.mul_le_mul_left a hpa
  have hB := Nat.mul_le_mul_left b hpb
  have hTotal := Nat.mul_le_mul_right (P-1) hSum
  have hPred : P-1+1 = P := by omega
  nlinarith only [hA,hB,hTotal,hPred]

theorem accumulated_arena_budget (C P a b localWords leftWords rightWords : ℕ)
    (ha : a < P) (hb : b < P) (hSum : a+b ≤ P)
    (hLocal : localWords ≤ C*P) (hLeft : leftWords ≤ C*a^2) (hRight : rightWords ≤ C*b^2) :
    localWords+leftWords+rightWords ≤ C*P^2 := by
  have h := Nat.mul_le_mul_left C (children_square_budget P a b ha hb hSum)
  nlinarith only [h,hLocal,hLeft,hRight]

end NLAPolynomialRecursionBudget
