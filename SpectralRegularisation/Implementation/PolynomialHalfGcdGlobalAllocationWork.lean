module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdAllocationBudgetWork

@[expose] public section

/-! Arithmetic composition of the actual local frontier formulas. This does
not assume or construct an execution. The first-return/division/second-entry
bounds must be supplied by their corresponding checked machine traces. -/

namespace NLAPolynomialHalfGcdGlobalAllocation

theorem second_child_reserve (k P a b start first divided child : ℕ)
    (ha : a < P) (hb : b < P) (hSum : a+b ≤ P)
    (hFirst : first ≤ start+(10000*(k+1))*a^2+(32+268*k)*P)
    (hDivided : divided ≤ first+(48+268*k)*P)
    (hEntry : child ≤ divided+(244+2680*k)*P) :
    child+(10000*(k+1))*b^2+(84+804*k)*P ≤ start+(10000*(k+1))*P^2 := by
  have bound : child ≤ start+(10000*(k+1))*a^2+(324+3216*k)*P := by
    calc
      child ≤ (start+(10000*(k+1))*a^2+(32+268*k)*P)+(48+268*k)*P+(244+2680*k)*P :=
        hEntry.trans (Nat.add_le_add_right (hDivided.trans (Nat.add_le_add_right hFirst _)) _)
      _ = _ := by ring
  calc
    _ ≤ (start+(10000*(k+1))*a^2+(324+3216*k)*P)+(10000*(k+1))*b^2+(84+804*k)*P :=
      Nat.add_le_add_right (Nat.add_le_add_right bound _) _
    _ = start+((408+4020*k)*P+(10000*(k+1))*a^2+(10000*(k+1))*b^2) := by ring
    _ ≤ _ := Nat.add_le_add_left
      (NLAPolynomialHalfGcdAllocationBudget.recursive_allocation k P a b _ _ _ ha hb hSum le_rfl le_rfl le_rfl) start

theorem second_child_room (k P a b start first divided child arena stack B : ℕ)
    (ha : a < P) (hb : b < P) (hSum : a+b ≤ P)
    (hFirst : first ≤ start+(10000*(k+1))*a^2+(32+268*k)*P)
    (hDivided : divided ≤ first+(48+268*k)*P)
    (hEntry : child ≤ divided+(244+2680*k)*P)
    (hB : start+(10000*(k+1))*P^2 ≤ B)
    (hStack : arena+start+(10000*(k+1))*P^2 ≤ stack) :
    child+(10000*(k+1))*b^2 ≤ B ∧ arena+child+(10000*(k+1))*b^2 ≤ stack := by
  have reserved := second_child_reserve k P a b start first divided child ha hb hSum hFirst hDivided hEntry
  have bound : child+(10000*(k+1))*b^2 ≤ start+(10000*(k+1))*P^2 := (Nat.le_add_right _ _).trans reserved
  refine ⟨bound.trans hB,?_⟩
  simpa only [Nat.add_assoc] using
    (Nat.add_le_add_left bound arena).trans (by simpa only [Nat.add_assoc] using hStack)

theorem after_second_child (k P a b start first divided child childFinal final : ℕ)
    (ha : a < P) (hb : b < P) (hSum : a+b ≤ P)
    (hFirst : first ≤ start+(10000*(k+1))*a^2+(32+268*k)*P)
    (hDivided : divided ≤ first+(48+268*k)*P)
    (hEntry : child ≤ divided+(244+2680*k)*P)
    (hChild : childFinal ≤ child+(10000*(k+1))*b^2)
    (hFinish : final ≤ childFinal+(84+804*k)*P) :
    final ≤ start+(10000*(k+1))*P^2 :=
  (hFinish.trans (Nat.add_le_add_right hChild _)).trans
    (second_child_reserve k P a b start first divided child ha hb hSum hFirst hDivided hEntry)

end NLAPolynomialHalfGcdGlobalAllocation
