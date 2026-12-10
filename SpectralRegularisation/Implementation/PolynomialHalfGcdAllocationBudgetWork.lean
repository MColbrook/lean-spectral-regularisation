module

public import SpectralRegularisation.Implementation.PolynomialRecursionBudgetWork
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Conservative arithmetic bounds for the actual relative bump-frontier
formulas, not a theorem that the whole recursive program executes. Bounds
on the concrete stage dimensions must still be derived by that induction.
Absolute arena/stack addresses are not converted into field words. -/

namespace NLAPolynomialHalfGcdAllocationBudget

theorem division_space (k P N M Q : ℕ) (hN : N ≤ 2*P) (hM : M ≤ P) (hQ : Q ≤ 4*P) :
    4*M+2*N+(10+67*k)*Q ≤ (48+268*k)*P := by
  calc
    _ ≤ 4*P+2*(2*P)+(10+67*k)*(4*P) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hM) (Nat.mul_le_mul_left 2 hN))
        (Nat.mul_le_mul_left (10+67*k) hQ)
    _ = _ := by ring

theorem matrix_space (k P Q : ℕ) (hP : 0 < P) (hQ : Q ≤ 4*P) :
    2+14*(P+Q)+8*((4+67*k)*(P+Q))+8*P ≤ (240+2680*k)*P := by
  have hW : P+Q ≤ 5*P := by omega
  have hTwo : 2 ≤ 2*P := by omega
  calc
    _ = 2+(46+536*k)*(P+Q)+8*P := by ring
    _ ≤ 2*P+(46+536*k)*(5*P)+8*P :=
      Nat.add_le_add_right (Nat.add_le_add hTwo (Nat.mul_le_mul_left (46+536*k) hW)) _
    _ = _ := by ring

theorem local_allocation (k P N M Q : ℕ) (hP : 0 < P)
    (hN : N ≤ 2*P) (hM : M ≤ P) (hQ : Q ≤ 4*P) :
    4*P+(12*P+4*((4+67*k)*P))+(4*M+2*N+(10+67*k)*Q)+
      (2+14*(P+Q)+8*((4+67*k)*(P+Q))+8*P)+4*P+
      (12*P+4*((4+67*k)*P))+(24*P+8*((4+67*k)*P)) ≤ (408+4020*k)*P := by
  have hd := division_space k P N M Q hN hM hQ
  have hm := matrix_space k P Q hP hQ
  have h := Nat.add_le_add hd hm
  nlinarith only [h]

theorem coefficient_covers (k : ℕ) : 408+4020*k ≤ 10000*(k+1) := by omega

theorem recursive_allocation (k P a b localWords leftWords rightWords : ℕ)
    (ha : a < P) (hb : b < P) (hSum : a+b ≤ P)
    (hLocal : localWords ≤ (408+4020*k)*P)
    (hLeft : leftWords ≤ (10000*(k+1))*a^2) (hRight : rightWords ≤ (10000*(k+1))*b^2) :
    localWords+leftWords+rightWords ≤ (10000*(k+1))*P^2 := by
  exact NLAPolynomialRecursionBudget.accumulated_arena_budget _ P a b localWords leftWords rightWords ha hb hSum
    (hLocal.trans (Nat.mul_le_mul_right P (coefficient_covers k))) hLeft hRight

end NLAPolynomialHalfGcdAllocationBudget
