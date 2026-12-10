module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionInvariantWork

@[expose] public section

/-! Point-update preservation for the two actual substitution loops. These
lemmas distinguish solved later rows from the still-zero earlier prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionInvariant
open NLAComplexSelectionMemory
open scoped BigOperators

theorem Entry.column_congr {n matrix values basis : ℕ} {initial a b : ℕ → ℝ}
    {r c : Fin n} (h : Entry n matrix values basis initial a r c)
    (hc : ∀ k : Fin n,basisWord n basis b k c=basisWord n basis a k c) :
    Entry n matrix values basis initial b r c :=
  h.congr (hc r) (fun k hk=>hc k)

theorem Outer.start {n matrix values basis : ℕ} {initial a b : ℕ → ℝ} (j : Fin n)
    (h : Outer n matrix values basis initial a j.val)
    (hw : ∀ r c : Fin n,basisWord n basis b r c=
      if r=j ∧ c=j then 1 else basisWord n basis a r c) :
    Inner n matrix values basis initial b j.val j.val := by
  constructor
  · intro r c hc
    apply (h.completed r c hc).column_congr
    intro k
    rw [hw,if_neg (by intro he;have hv:=congrArg Fin.val he.2;omega)]
  · intro r c hc hr
    have hec : c=j := Fin.ext hc
    subst c
    by_cases her : r=j
    · subst r
      have ho : basisWord n basis b j j=1 := by rw [hw,if_pos ⟨rfl,rfl⟩]
      exact ⟨fun hh=>by omega,fun hh=>ho,fun hh=>by omega⟩
    · have hz : basisWord n basis b r j=0 := by
        rw [hw,if_neg (fun he=>her he.1),h.future r j le_rfl]
      exact ⟨fun hh=>hz,fun hh=>False.elim (her hh),fun hh=>by omega⟩
  · intro r c hc hr
    have hec : c=j := Fin.ext hc
    subst c
    rw [hw,if_neg (by intro he;have hv:=congrArg Fin.val he.1;omega),h.future r j le_rfl]
  · intro r c hc
    rw [hw,if_neg (by intro he;have hv:=congrArg Fin.val he.2;omega),h.future r c (by omega)]

theorem Inner.update {n matrix values basis : ℕ} {initial a b : ℕ → ℝ}
    (i j : Fin n) (hij : i < j)
    (h : Inner n matrix values basis initial a j.val (i.val+1))
    (hw : ∀ r c : Fin n,r≠i ∨ c≠j →
      basisWord n basis b r c=basisWord n basis a r c)
    (hRec : recurrence n matrix values basis initial b i j) :
    Inner n matrix values basis initial b j.val i.val := by
  constructor
  · intro r c hc
    apply (h.previous r c hc).column_congr
    intro k
    apply hw k c
    right
    intro he
    have hv:=congrArg Fin.val he
    omega
  · intro r c hc hr
    have hec : c=j := Fin.ext hc
    subst c
    by_cases her : r=i
    · subst r
      exact ⟨fun hh=>by omega,fun hh=>by subst j;exact (lt_irrefl _ hij).elim,fun hh=>hRec⟩
    · have old:=h.completed r j rfl (by
        have hn : r.val≠i.val := by intro he;exact her (Fin.ext he)
        omega)
      apply old.congr (hw r j (Or.inl her))
      intro k hk
      apply hw k j
      left
      intro he
      have hv:=congrArg Fin.val he
      change r.val < k.val at hk
      omega
  · intro r c hc hr
    rw [hw r c (Or.inl (by intro he;have hv:=congrArg Fin.val he;omega))]
    exact h.zero r c hc (by omega)
  · intro r c hc
    rw [hw r c (Or.inr (by intro he;have hv:=congrArg Fin.val he;omega))]
    exact h.future r c hc

theorem put_diagonal_words (n basis : ℕ) (a : ℕ → ℝ) (j r c : Fin n) :
    basisWord n basis (putWord a basis (j.val*n+j.val) 1) r c=
      if r=j ∧ c=j then 1 else basisWord n basis a r c := by
  by_cases he : r=j ∧ c=j
  · rcases he with ⟨rfl,rfl⟩
    simp [basisWord,putWord_same]
  · rw [if_neg he]
    apply putWord_other
    intro hflat
    have hr:=congrArg (fun t=>t/n) hflat
    have hc:=congrArg (fun t=>t%n) hflat
    rw [NLASeedDescendingVandermondeMemory.flatten_div n r.val c.val c.is_lt,
      NLASeedDescendingVandermondeMemory.flatten_div n j.val j.val j.is_lt] at hr
    rw [NLASeedDescendingVandermondeMemory.flatten_mod n r.val c.val c.is_lt,
      NLASeedDescendingVandermondeMemory.flatten_mod n j.val j.val j.is_lt] at hc
    exact he ⟨Fin.ext hr,Fin.ext hc⟩

end NLASeedTriangularSubstitutionInvariant
end
