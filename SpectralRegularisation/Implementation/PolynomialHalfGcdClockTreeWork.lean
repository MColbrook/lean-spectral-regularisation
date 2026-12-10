module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockBoundsWork

@[expose] public section

/-! A closed proof-only recurrence envelope. It is not evaluated by the
machine and does not supply an execution witness. The later fast asymptotic
estimate remains separate from this finite natural-valued clock bound. -/

noncomputable section
namespace NLAPolynomialHalfGcdClockTree
open NLAPolynomialHalfGcdClockBounds

def clockTree (radix B P : ℕ) : ℕ :=
  if P = 0 then 0 else if P ≤ 1 then 24*P+280 else
    nodeLocal radix B P+
      (((Finset.range P).product (Finset.range P)).attach.sup fun ab =>
        if ab.val.1 ≤ P-P/2 ∧ ab.val.2 ≤ P-P/2 ∧ ab.val.1+ab.val.2 ≤ P then
          clockTree radix B ab.val.1+clockTree radix B ab.val.2 else 0)
termination_by P
decreasing_by
  all_goals
    have h := Finset.mem_product.mp ab.property
    first | exact Finset.mem_range.mp h.1 | exact Finset.mem_range.mp h.2

theorem clockTree_zero (radix B : ℕ) : clockTree radix B 0 = 0 := by
  rw [clockTree]
  simp

theorem base_le (radix B P : ℕ) (hP : 0 < P) : 24*P+280 ≤ clockTree radix B P := by
  rw [clockTree]
  split_ifs with hz hSmall
  · omega
  · rfl
  · have localBound : 24*P+280 ≤ nodeLocal radix B P := by
      unfold nodeLocal firstLocal
      omega
    exact localBound.trans (Nat.le_add_right _ _)

theorem children_le (radix B P a b : ℕ) (hP : 2 ≤ P) (ha : a < P) (hb : b < P)
    (haHalf : a ≤ P-P/2) (hbHalf : b ≤ P-P/2) (hSum : a+b ≤ P) :
    clockTree radix B a+clockTree radix B b+nodeLocal radix B P ≤ clockTree radix B P := by
  have mem : (a,b) ∈ (Finset.range P).product (Finset.range P) := by
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩
  conv_rhs => rw [clockTree]
  simp only [show P ≠ 0 by omega,show ¬P ≤ 1 by omega,ite_false]
  have h := Finset.le_sup (s := ((Finset.range P).product (Finset.range P)).attach)
    (f := fun ab => if ab.val.1 ≤ P-P/2 ∧ ab.val.2 ≤ P-P/2 ∧ ab.val.1+ab.val.2 ≤ P then
      clockTree radix B ab.val.1+clockTree radix B ab.val.2 else 0)
    (b := ⟨(a,b),mem⟩) (by simp)
  simp only [haHalf,hbHalf,hSum,and_self,ite_true] at h
  omega

end NLAPolynomialHalfGcdClockTree
end
