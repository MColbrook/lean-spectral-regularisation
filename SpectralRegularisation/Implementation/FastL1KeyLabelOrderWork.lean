module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Ordering of the two stored boundary fields. Std's existing pairwise
map, conjunction and indexed-order lemmas are reused directly. The full
three-word sorter order projects monotonically to these two fields. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1KeyLabelOrder
open NLAFastL1Record

@[reducible]
def Before (a b : Record) : Prop:=key a<key b ∨ key a=key b ∧ label a ≤ label b

@[reducible]
def Earlier (a b : Record) : Prop:=key a<key b ∨ key a=key b ∧ label a<label b

theorem before_refl (a : Record) : Before a a:=Or.inr ⟨rfl,le_rfl⟩

theorem before_of_earlier (a b : Record) (h : Earlier a b) : Before a b := by
  rcases h with h|⟨hk,hl⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk,hl.le⟩

theorem before_of_record_le (a b : Record) (h : a ≤ b) : Before a b := by
  rcases (NLAFastL1Record.le_iff a b).mp h with h|⟨hk,hl|⟨hl,hp⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨hk,hl.le⟩
  · exact Or.inr ⟨hk,le_of_eq hl⟩

theorem earlier_of_le_ne_label (a b : Record) (h : a ≤ b) (hne : label a≠label b) : Earlier a b := by
  rcases before_of_record_le a b h with hKey|⟨hKey,hLabel⟩
  · exact Or.inl hKey
  · refine Or.inr ⟨hKey,?_⟩
    rcases lt_trichotomy (label a) (label b) with hl|hl|hl
    · exact hl
    · exact False.elim (hne hl)
    · linarith

theorem not_before_reverse (a b : Record) (h : Earlier a b) : ¬Before b a := by
  intro hb
  rcases h with hk|⟨hk,hl⟩ <;> rcases hb with hk'|⟨hk',hl'⟩ <;> linarith

theorem earlier_trans (a b c : Record) (hab : Earlier a b) (hbc : Earlier b c) : Earlier a c := by
  rcases hab with hk|⟨hk,hl⟩
  · rcases hbc with hk'|⟨hk',hl'⟩ <;> left <;> linarith
  · rcases hbc with hk'|⟨hk',hl'⟩
    · left;linarith
    · exact Or.inr ⟨hk.trans hk',hl.trans hl'⟩

theorem before_key_le (a b : Record) (h : Before a b) : key a ≤ key b := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  · exact le_of_eq h

theorem pairwise_earlier (xs : List Record) (hSorted : xs.Pairwise (· ≤ ·))
    (hLabels : (xs.map label).Nodup) : xs.Pairwise Earlier := by
  have hLabelPairs : xs.Pairwise (fun a b=>label a≠label b):=
    List.Pairwise.of_map label (fun _ _ h=>h) hLabels
  exact List.Pairwise.imp₂ (fun a b hab hne=>earlier_of_le_ne_label a b hab hne) hSorted hLabelPairs

theorem getD_eq_getElem (xs : List Record) (i : ℕ) (fallback : Record) (hi : i<xs.length) :
    xs.getD i fallback=xs[i] := by simp [hi]

theorem earlier_getD (xs : List Record) (h : xs.Pairwise Earlier) (i j : ℕ) (fallback : Record)
    (hi : i<xs.length) (hj : j<xs.length) (hij : i<j) :
    Earlier (xs.getD i fallback) (xs.getD j fallback) := by
  rw [getD_eq_getElem xs i fallback hi,getD_eq_getElem xs j fallback hj]
  exact List.Pairwise.rel_getElem_of_lt hi hj h hij

theorem before_iff_rank_le (xs : List Record) (h : xs.Pairwise Earlier) (i j : ℕ) (fallback : Record)
    (hi : i<xs.length) (hj : j<xs.length) :
    Before (xs.getD i fallback) (xs.getD j fallback) ↔ i ≤ j := by
  constructor
  · intro hb
    by_contra hn
    have hEarlier:=earlier_getD xs h j i fallback hj hi (by omega)
    exact not_before_reverse _ _ hEarlier hb
  · intro hij
    by_cases heq : i=j
    · subst i;exact before_refl _
    · exact before_of_earlier _ _ (earlier_getD xs h i j fallback hi hj (by omega))

end NLAFastL1KeyLabelOrder
end
