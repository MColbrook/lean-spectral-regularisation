module

/- Read the actual zero count at the physical hull bottom; prove that the
   later positive-edge loop preserves all prefix endpoint words. -/
public import SpectralRegularisation.Implementation.ComputedHullBoundariesWork

@[expose] public section

noncomputable section
namespace NLAZeroHullPrefixMemory
open NLAHullWordStack NLAFilledHullArrayValues NLAHullRadiusArrayLoop
open NLAComputedHullBoundaries NLARadiusEndpointBlockWriter

theorem stackRep_bottom_word (memory : ℕ → ℝ) (base k : ℕ) (stack : List WordVertex)
    (hBottom : EndsAt k stack) (hRep : StackRep memory base stack) : memory base = (k : ℝ) := by
  induction stack with
  | nil => exact hBottom.elim
  | cons a tail ih =>
    cases tail with
    | nil =>
      change a.1 = k at hBottom
      simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero,hBottom] using hRep.2.1
    | cons b rest => exact ih hBottom hRep.1

theorem bottom_le_head (c : ArrayInputs) (k : ℕ) (tail : List WordVertex) (b : WordVertex)
    (hValid : Valid c (b::tail)) (hBottom : EndsAt k (b::tail)) : k ≤ b.1 := by
  induction tail generalizing b with
  | nil => change b.1 = k at hBottom;omega
  | cons a rest ih =>
    have h := ih a hValid.2.2.2.2 hBottom
    have hOrder := hValid.2.2.1
    omega

theorem fillPairs_before (c : ArrayInputs) (memory : ℕ → ℝ) (start count i : ℕ) (l u : ℝ)
    (hStart : i < start) (hi : i < c.m) (hBound : start+count ≤ c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) :
    fillPairs memory c.leftBase c.rightBase start count l u (c.leftBase+i) = memory (c.leftBase+i) ∧
    fillPairs memory c.leftBase c.rightBase start count l u (c.rightBase+i) = memory (c.rightBase+i) := by
  constructor
  · apply fillPairs_frame
    · exact Or.inl (by omega)
    · rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · apply fillPairs_frame
    · rcases hSeparate with h|h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · exact Or.inl (by omega)

theorem filledHull_below (c : ArrayInputs) (k i : ℕ) (hi : i < k) (him : i < c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) :
    ∀ (tail : List WordVertex) (b : WordVertex) (memory : ℕ → ℝ),
      Valid c (b::tail) → EndsAt k (b::tail) →
      filledHull memory c (b::tail) (c.leftBase+i) = memory (c.leftBase+i) ∧
      filledHull memory c (b::tail) (c.rightBase+i) = memory (c.rightBase+i) := by
  intro tail
  induction tail with
  | nil => intro b memory hValid hBottom;exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    intro b memory hValid hBottom
    have hMin := bottom_le_head c k rest a hValid.2.2.2.2 hBottom
    have hOrder := hValid.2.2.1
    have hEnd : a.1+(b.1-a.1) = b.1 := by omega
    have hFill := fillPairs_before c memory a.1 (b.1-a.1) i
      (NLARootRadiusEndpoints.endpoints c.m c.B (NLAHullEdgeRadiusMachine.estimate a b c.N)).1
      (NLARootRadiusEndpoints.endpoints c.m c.B (NLAHullEdgeRadiusMachine.estimate a b c.N)).2
      (by omega) him (by rw [hEnd];exact hValid.2.1) hSeparate
    let next := fillPairs memory c.leftBase c.rightBase a.1 (b.1-a.1)
      (NLARootRadiusEndpoints.endpoints c.m c.B (NLAHullEdgeRadiusMachine.estimate a b c.N)).1
      (NLARootRadiusEndpoints.endpoints c.m c.B (NLAHullEdgeRadiusMachine.estimate a b c.N)).2
    have hTail := ih a next hValid.2.2.2.2 hBottom
    exact ⟨hTail.1.trans hFill.1,hTail.2.trans hFill.2⟩

end NLAZeroHullPrefixMemory
end
