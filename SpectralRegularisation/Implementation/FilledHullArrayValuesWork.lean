module

/- Simultaneous final endpoint values under explicit output separation.
   The existing executable array theorem gives filledHull outside its work
   interval; these lemmas identify both arrays at every covered root rank. -/
public import SpectralRegularisation.Implementation.HullRadiusArrayLoopWork

@[expose] public section

noncomputable section
namespace NLAFilledHullArrayValues
open NLAHullWordStack NLAHullRadiusArrayLoop NLARadiusEndpointBlockWriter
open NLAHullEdgeRadiusMachine NLARootRadiusEndpoints

def EndsAt (k : ℕ) : List WordVertex → Prop
  | [] => False
  | [a] => a.1 = k
  | _::a::rest => EndsAt k (a::rest)

theorem fillPairs_after (c : ArrayInputs) (memory : ℕ → ℝ) (start count i : ℕ) (l u : ℝ)
    (hEnd : start+count ≤ i) (hi : i < c.m) (hBound : start+count ≤ c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) :
    fillPairs memory c.leftBase c.rightBase start count l u (c.leftBase+i) = memory (c.leftBase+i) ∧
    fillPairs memory c.leftBase c.rightBase start count l u (c.rightBase+i) = memory (c.rightBase+i) := by
  constructor
  · apply fillPairs_frame
    · exact Or.inr (by omega)
    · rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · apply fillPairs_frame
    · rcases hSeparate with h|h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem fillPairs_at (c : ArrayInputs) (memory : ℕ → ℝ) (start count i : ℕ) (l u : ℝ)
    (hStart : start ≤ i) (hEnd : i < start+count) (hBound : start+count ≤ c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) :
    fillPairs memory c.leftBase c.rightBase start count l u (c.leftBase+i) = l ∧
    fillPairs memory c.leftBase c.rightBase start count l u (c.rightBase+i) = u := by
  have hDisjoint : c.leftBase+start+count ≤ c.rightBase+start ∨
      c.rightBase+start+count ≤ c.leftBase+start := by
    rcases hSeparate with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have h := fillPairs_values memory c.leftBase c.rightBase start count l u hDisjoint (i-start) (by omega)
  simpa only [show c.leftBase+start+(i-start) = c.leftBase+i by omega,
    show c.rightBase+start+(i-start) = c.rightBase+i by omega] using h

theorem filledHull_above (c : ArrayInputs) (i : ℕ) (hi : i < c.m)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) :
    ∀ (tail : List WordVertex) (b : WordVertex) (memory : ℕ → ℝ),
      Valid c (b::tail) → b.1 ≤ i →
      filledHull memory c (b::tail) (c.leftBase+i) = memory (c.leftBase+i) ∧
      filledHull memory c (b::tail) (c.rightBase+i) = memory (c.rightBase+i) := by
  intro tail
  induction tail with
  | nil => intro b memory hValid hb;exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    intro b memory hValid hb
    have hab := hValid.2.2.1
    have hEnd : a.1+(b.1-a.1) = b.1 := by omega
    let l := (endpoints c.m c.B (estimate a b c.N)).1
    let u := (endpoints c.m c.B (estimate a b c.N)).2
    let next := fillPairs memory c.leftBase c.rightBase a.1 (b.1-a.1) l u
    have hFill := fillPairs_after c memory a.1 (b.1-a.1) i l u (by omega) hi (by omega) hSeparate
    have hTail := ih a next hValid.2.2.2.2 (by omega)
    exact ⟨hTail.1.trans hFill.1,hTail.2.trans hFill.2⟩

/-- Every index from the bottom vertex through the head-1 is written in
    both arrays by the same actual edge endpoints. All edge widths retained. -/
theorem filledHull_values (c : ArrayInputs) (k i : ℕ)
    (hSeparate : Separate c.leftBase c.m c.rightBase c.m) (hk : k ≤ i) :
    ∀ (tail : List WordVertex) (b : WordVertex) (memory : ℕ → ℝ),
      Valid c (b::tail) → EndsAt k (b::tail) → i < b.1 →
      ∃ above right left rest,
        b::tail = above++right::left::rest ∧ left.1 ≤ i ∧ i < right.1 ∧
        filledHull memory c (b::tail) (c.leftBase+i) = (endpoints c.m c.B (estimate left right c.N)).1 ∧
        filledHull memory c (b::tail) (c.rightBase+i) = (endpoints c.m c.B (estimate left right c.N)).2 := by
  intro tail
  induction tail with
  | nil =>
    intro b memory hValid hBottom hb
    change b.1 = k at hBottom
    omega
  | cons a rest ih =>
    intro b memory hValid hBottom hb
    have hab := hValid.2.2.1
    have hEnd : a.1+(b.1-a.1) = b.1 := by omega
    have hi : i < c.m := hb.trans_le hValid.2.1
    let l := (endpoints c.m c.B (estimate a b c.N)).1
    let u := (endpoints c.m c.B (estimate a b c.N)).2
    let next := fillPairs memory c.leftBase c.rightBase a.1 (b.1-a.1) l u
    by_cases ha : a.1 ≤ i
    · have hFill := fillPairs_at c memory a.1 (b.1-a.1) i l u ha (by omega)
        (by rw [hEnd];exact hValid.2.1) hSeparate
      have hAfter := filledHull_above c i hi hSeparate rest a next hValid.2.2.2.2 ha
      exact ⟨[],b,a,rest,rfl,ha,hb,hAfter.1.trans hFill.1,hAfter.2.trans hFill.2⟩
    · obtain ⟨above,right,left,tail,hList,hL,hR,hLeft,hRight⟩ :=
        ih a next hValid.2.2.2.2 hBottom (by omega)
      refine ⟨b::above,right,left,tail,?_,hL,hR,hLeft,hRight⟩
      simpa only [List.cons_append] using congrArg (b::·) hList

end NLAFilledHullArrayValues
end
