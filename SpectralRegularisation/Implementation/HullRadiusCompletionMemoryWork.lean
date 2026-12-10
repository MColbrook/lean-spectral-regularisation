module

/- Explicit separation and metadata facts at the zero/positive join. -/
public import SpectralRegularisation.Implementation.ZeroHullPrefixCallerWork

@[expose] public section

noncomputable section
namespace NLAHullRadiusCompletionMemory
open NLAHullWordStack NLAHullRadiusArrayLoop NLARadiusEndpointBlockWriter
open NLAZeroHullPrefixExecution NLAZeroHullPrefixMemory NLAFilledHullArrayValues

theorem prefix_writes_preserve_hull (c : ArrayInputs) (k : ℕ) (hk : k ≤ c.m)
    (stack : List WordVertex) (hLayout : HullLayout c stack.length)
    (memory : ℕ → ℝ) (l u : ℝ) (hRep : StackRep memory c.stackBase stack) :
    StackRep (fillPairs memory c.leftBase c.rightBase 0 k l u) c.stackBase stack := by
  apply stackRep_congr memory _ c.stackBase stack hRep
  intro x hLo hHi
  apply fillPairs_frame
  · rcases hLayout.2.1 with h|h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rcases hLayout.2.2 with h|h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem prefix_pair_values (c : ArrayInputs) (k : ℕ) (hk : k ≤ c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) (memory : ℕ → ℝ) (l u : ℝ) :
    ∀ i < k,
      fillPairs memory c.leftBase c.rightBase 0 k l u (c.leftBase+i) = l ∧
      fillPairs memory c.leftBase c.rightBase 0 k l u (c.rightBase+i) = u := by
  have hDisjoint : c.leftBase+k ≤ c.rightBase ∨ c.rightBase+k ≤ c.leftBase := by
    rcases hSeparate with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  simpa only [Nat.add_zero] using fillPairs_values memory c.leftBase c.rightBase 0 k l u hDisjoint

theorem endpoint_indices_protected (r : ℕ)
    (hr : r ∈ [170,171,190,195,196,197,198,199]) : ProtectedIndex r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [ProtectedIndex]

theorem edge_loop_preserves_zero_prefix (c : ArrayInputs) (k : ℕ) (hk : k ≤ c.m)
    (stack : List WordVertex) (hValid : Valid c stack) (hBottom : EndsAt k stack)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m)
    (hLeftWork : c.leftBase+c.m ≤ c.workBase) (hRightWork : c.rightBase+c.m ≤ c.workBase)
    (memory final : ℕ → ℝ) (l u : ℝ)
    (hValues : ∀ i < k, memory (c.leftBase+i) = l ∧ memory (c.rightBase+i) = u)
    (hFinal : ∀ address, OutsideWork c address → final address = filledHull memory c stack address) :
    ∀ i < k, final (c.leftBase+i) = l ∧ final (c.rightBase+i) = u := by
  intro i hi
  have him : i < c.m := hi.trans_le hk
  cases stack with
  | nil => exact hBottom.elim
  | cons b tail =>
    have hBelow := filledHull_below c k i hi him hSeparate tail b memory hValid hBottom
    exact ⟨(hFinal _ (Or.inl (by omega))).trans (hBelow.1.trans (hValues i hi).1),
      (hFinal _ (Or.inl (by omega))).trans (hBelow.2.trans (hValues i hi).2)⟩

end NLAHullRadiusCompletionMemory
end
