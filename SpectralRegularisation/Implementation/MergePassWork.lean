module

public import Mathlib.Data.List.Sort
public import Mathlib.Tactic

@[expose] public section

/-! AI mathematical adjacent-run merge pass; an executed RAM pass and its cost
are separate. The comparator is exactly decide (u<=v). -/
namespace NLAMergePass
variable {α : Type*} [LinearOrder α]

def mergePass (w : ℕ) (xs : List α) : List α :=
  if hw : w=0 then xs else
    if hx : xs=[] then [] else
      List.merge (xs.take w) ((xs.drop w).take w) (fun u v => decide (u≤v)) ++
        mergePass w (xs.drop (w+w))
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have hxlen : 0<xs.length := List.length_pos_iff.mpr hx
  omega

theorem mergePass_zero (xs : List α) : mergePass 0 xs=xs := by rw [mergePass]; simp

theorem mergePass_nil (w : ℕ) : mergePass w ([] : List α)=[] := by rw [mergePass]; simp

theorem mergePass_eq (w : ℕ) (xs : List α) (hw : 0<w) (hx : xs≠[]) :
    mergePass w xs=List.merge (xs.take w) ((xs.drop w).take w) (fun u v => decide (u≤v)) ++
      mergePass w (xs.drop (w+w)) := by
  rw [mergePass]
  simp [ne_of_gt hw,hx]

theorem mergePass_perm (w : ℕ) (xs : List α) : (mergePass w xs).Perm xs := by
  have hAux : ∀ n : ℕ, ∀ ys : List α, ys.length=n → (mergePass w ys).Perm ys := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ys hlen
      by_cases hw : w=0
      · simp [hw,mergePass_zero]
      by_cases hy : ys=[]
      · simp [hy,mergePass_nil]
      have hpos : 0<ys.length := List.length_pos_iff.mpr hy
      have hdrop : (ys.drop (w+w)).length<n := by simp only [List.length_drop]; omega
      have ht := ih (ys.drop (w+w)).length hdrop (ys.drop (w+w)) rfl
      rw [mergePass_eq w ys (by omega) hy]
      have hm : (List.merge (ys.take w) ((ys.drop w).take w) (fun u v=>decide (u≤v))).Perm
          (ys.take w ++ (ys.drop w).take w) := List.merge_perm_append (fun u v => decide (u≤v))
      have hp:=hm.append ht
      simpa only [←List.take_add,List.take_append_drop] using hp
  exact hAux xs.length xs rfl

theorem mergePass_length (w : ℕ) (xs : List α) : (mergePass w xs).length=xs.length :=
  (mergePass_perm w xs).length_eq

end NLAMergePass
