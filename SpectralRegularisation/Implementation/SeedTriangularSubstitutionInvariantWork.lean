module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeMemoryWork

@[expose] public section

/-! Mathematical column invariants for the ordinary descending substitution
loop. All recurrences refer to the fixed input T and value words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionInvariant
open NLAComplexSelectionMemory NLASeedDescendingVandermondeMemory
open scoped BigOperators

def basisWord (n basis : ℕ) (memory : ℕ → ℝ) (r c : Fin n) : ℂ :=
  word memory basis (r.val*n+c.val)

def recurrence (n matrix values basis : ℕ) (initial current : ℕ → ℝ) (r c : Fin n) : Prop :=
  (word initial values c.val-word initial matrix (r.val*n+r.val))*
      basisWord n basis current r c =
    ∑ k : Fin n,if r < k then word initial matrix (r.val*n+k.val)*
      basisWord n basis current k c else 0

def Entry (n matrix values basis : ℕ) (initial current : ℕ → ℝ) (r c : Fin n) : Prop :=
  (c < r → basisWord n basis current r c=0) ∧
  (r=c → basisWord n basis current r c=1) ∧
  (r < c → recurrence n matrix values basis initial current r c)

structure Outer (n matrix values basis : ℕ) (initial current : ℕ → ℝ) (j : ℕ) : Prop where
  completed : ∀ r c : Fin n,c.val < j → Entry n matrix values basis initial current r c
  future : ∀ r c : Fin n,j ≤ c.val → basisWord n basis current r c=0

structure Inner (n matrix values basis : ℕ) (initial current : ℕ → ℝ) (j i : ℕ) : Prop where
  previous : ∀ r c : Fin n,c.val < j → Entry n matrix values basis initial current r c
  completed : ∀ r c : Fin n,c.val=j → i ≤ r.val → Entry n matrix values basis initial current r c
  zero : ∀ r c : Fin n,c.val=j → r.val < i → basisWord n basis current r c=0
  future : ∀ r c : Fin n,j < c.val → basisWord n basis current r c=0

theorem flatten_ne_of_column_ne {n : ℕ} (r c i j : Fin n) (h : c≠j) :
    r.val*n+c.val≠i.val*n+j.val := by
  intro he
  have hm:=congrArg (fun t=>t%n) he
  rw [flatten_mod n r.val c.val c.is_lt,flatten_mod n i.val j.val j.is_lt] at hm
  exact h (Fin.ext hm)

theorem flatten_ne_of_row_ne {n : ℕ} (r c i j : Fin n) (h : r≠i) :
    r.val*n+c.val≠i.val*n+j.val := by
  intro he
  have hm:=congrArg (fun t=>t/n) he
  rw [flatten_div n r.val c.val c.is_lt,flatten_div n i.val j.val j.is_lt] at hm
  exact h (Fin.ext hm)

theorem Entry.congr {n matrix values basis : ℕ} {initial a b : ℕ → ℝ} {r c : Fin n}
    (h : Entry n matrix values basis initial a r c)
    (hEntry : basisWord n basis b r c=basisWord n basis a r c)
    (hTail : ∀ k : Fin n,r < k → basisWord n basis b k c=basisWord n basis a k c) :
    Entry n matrix values basis initial b r c := by
  refine ⟨fun hc=>hEntry.trans (h.1 hc),fun he=>hEntry.trans (h.2.1 he),?_⟩
  intro hrc
  unfold recurrence
  rw [hEntry]
  have ht : (∑ k : Fin n,if r < k then word initial matrix (r.val*n+k.val)*
      basisWord n basis b k c else 0)=
      ∑ k : Fin n,if r < k then word initial matrix (r.val*n+k.val)*
        basisWord n basis a k c else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hlt : r < k
    · rw [if_pos hlt,if_pos hlt,hTail k hlt]
    · simp only [if_neg hlt]
  rw [ht]
  exact h.2.2 hrc

theorem initial_outer (n matrix values basis : ℕ) (initial current : ℕ → ℝ)
    (hz : ∀ r c : Fin n,basisWord n basis current r c=0) :
    Outer n matrix values basis initial current 0 :=
  ⟨fun r c hc=>by omega,fun r c hc=>hz r c⟩

theorem Inner.finish {n matrix values basis j : ℕ} {initial current : ℕ → ℝ}
    (h : Inner n matrix values basis initial current j 0) :
    Outer n matrix values basis initial current (j+1) := by
  constructor
  · intro r c hc
    by_cases hj : c.val < j
    · exact h.previous r c hj
    · exact h.completed r c (by omega) (by omega)
  · intro r c hc
    exact h.future r c (by omega)

theorem Outer.complete {n matrix values basis : ℕ} {initial current : ℕ → ℝ}
    (h : Outer n matrix values basis initial current n) :
    ∀ r c : Fin n,Entry n matrix values basis initial current r c :=
  fun r c=>h.completed r c c.is_lt

end NLASeedTriangularSubstitutionInvariant
end
