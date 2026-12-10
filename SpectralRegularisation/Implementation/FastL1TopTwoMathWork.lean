module

public import SpectralRegularisation.Implementation.FastL1DefinitionsWork

@[expose] public section

/-! Two distinct original labels suffice for excluding any query label.
This is a finite-set invariant for the ordinary segment-tree cells;
the eventual raw endpoint must construct it by actual insertions. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwo

def Minimum (f : ℕ → ℝ) (S : Finset ℕ) : Option ℕ → Prop
  | none => S=∅
  | some i => i∈S ∧ ∀ j,j∈S → f i ≤ f j

def eraseFirst (S : Finset ℕ) : Option ℕ → Finset ℕ
  | none => S
  | some i => S.erase i

structure BestTwo (f : ℕ → ℝ) (S : Finset ℕ) (first second : Option ℕ) : Prop where
  first_minimum : Minimum f S first
  second_minimum : Minimum f (eraseFirst S first) second

def without (first second : Option ℕ) (query : ℕ) : Option ℕ :=
  if first=some query then second else first

def insertMin (f : ℕ → ℝ) (j : ℕ) : Option ℕ → Option ℕ
  | none => some j
  | some i => if f j<f i then some j else some i

def insertBest (f : ℕ → ℝ) (j : ℕ) (first second : Option ℕ) : Option ℕ × Option ℕ :=
  match first with
  | none => (some j,none)
  | some i => if f j<f i then (some j,some i)
      else (some i,if j=i then second else insertMin f j second)

theorem empty_best (f : ℕ → ℝ) : BestTwo f ∅ none none := ⟨rfl,rfl⟩

theorem without_minimum {f : ℕ → ℝ} {S : Finset ℕ} {a b : Option ℕ}
    (h : BestTwo f S a b) (query : ℕ) : Minimum f (S.erase query) (without a b query) := by
  cases a with
  | none =>
    have hEmpty : S=∅:=h.first_minimum
    simp [without,Minimum,hEmpty]
  | some i =>
    by_cases hi : i=query
    · subst i
      simpa only [without,if_pos rfl,if_true,eraseFirst] using h.second_minimum
    · have hFirst : i∈S ∧ ∀ j,j∈S → f i ≤ f j:=h.first_minimum
      have hDifferent : (some i:Option ℕ)≠some query:=by simpa using hi
      simp only [without,if_neg hDifferent,Minimum]
      refine ⟨by simp [hi,hFirst.1],?_⟩
      intro j hj
      exact hFirst.2 j (Finset.mem_of_mem_erase hj)

theorem minimum_insert {f : ℕ → ℝ} {S : Finset ℕ} {a : Option ℕ}
    (h : Minimum f S a) (j : ℕ) : Minimum f (insert j S) (insertMin f j a) := by
  cases a with
  | none =>
    have hEmpty : S=∅:=h
    simp [insertMin,Minimum,hEmpty]
  | some i =>
    have hFirst : i∈S ∧ ∀ k,k∈S → f i ≤ f k:=h
    by_cases hNew : f j<f i
    · simp only [insertMin,if_pos hNew,Minimum]
      refine ⟨Finset.mem_insert_self j S,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact le_rfl
      · exact hNew.le.trans (hFirst.2 k hk)
    · simp only [insertMin,if_neg hNew,Minimum]
      refine ⟨Finset.mem_insert_of_mem hFirst.1,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact le_of_not_gt hNew
      · exact hFirst.2 k hk

theorem insert_best_correct {f : ℕ → ℝ} {S : Finset ℕ} {a b : Option ℕ}
    (h : BestTwo f S a b) (j : ℕ) :
    BestTwo f (insert j S) (insertBest f j a b).1 (insertBest f j a b).2 := by
  cases a with
  | none =>
    have hEmpty : S=∅:=h.first_minimum
    simp only [insertBest]
    constructor <;> simp [Minimum,eraseFirst,hEmpty]
  | some i =>
    have hFirst : i∈S ∧ ∀ k,k∈S → f i ≤ f k:=h.first_minimum
    have hMin:=minimum_insert h.first_minimum j
    by_cases hNew : f j<f i
    · have hj : j∉S:=by
        intro hj
        exact (not_lt_of_ge (hFirst.2 j hj)) hNew
      simp only [insertBest,if_pos hNew,Prod.fst,Prod.snd]
      constructor
      · simpa only [insertMin,if_pos hNew] using hMin
      · simpa only [eraseFirst,Finset.erase_insert hj] using h.first_minimum
    · simp only [insertBest,if_neg hNew,Prod.fst,Prod.snd]
      constructor
      · simpa only [insertMin,if_neg hNew] using hMin
      · by_cases hSame : j=i
        · subst j
          simpa only [if_pos rfl,if_true,Finset.insert_eq_of_mem hFirst.1] using h.second_minimum
        · have hSecond:=minimum_insert h.second_minimum j
          simpa [if_neg hSame,eraseFirst,Finset.erase_insert,Finset.erase_insert_of_ne,hSame,Ne.symm hSame] using hSecond

end NLAFastL1TopTwo
end
