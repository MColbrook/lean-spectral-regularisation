module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowMemoryDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantAlgebraDraftWork

@[expose] public section

/-! Mathematical invariant for the actual increasing-column loop. The partial matrix is a
proof ghost derived from executed memory updates. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft

def subtractPrefix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k)
    (factor : ℂ) (stop : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun row col=>if row=i ∧ j.val ≤ col.val ∧ col.val < stop then A i col-factor*A j col else A row col

theorem subtractPrefix_initial {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) (factor : ℂ) :
    subtractPrefix A i j factor j.val=A := by
  ext row col
  have hn : ¬(row=i ∧ j.val ≤ col.val ∧ col.val < j.val) := by omega
  simp [subtractPrefix,hn]

theorem subtractPrefix_pivot {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k)
    (factor : ℂ) (stop : ℕ) (hij : i ≠ j) (col : Fin k) :
    subtractPrefix A i j factor stop j col=A j col := by
  simp [subtractPrefix,Ne.symm hij]

theorem subtractPrefix_current {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j c : Fin k)
    (factor : ℂ) : subtractPrefix A i j factor c.val i c=A i c := by
  simp [subtractPrefix]

theorem subtractPrefix_next {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j c : Fin k)
    (factor : ℂ) (hij : i ≠ j) (hc : j.val ≤ c.val) :
    entryChanged (subtractPrefix A i j factor c.val) i c
      (subtractPrefix A i j factor c.val i c-factor*subtractPrefix A i j factor c.val j c)=
        subtractPrefix A i j factor (c.val+1) := by
  rw [subtractPrefix_current,subtractPrefix_pivot A i j factor c.val hij c]
  ext row col
  by_cases hCell : row=i ∧ col=c
  · rcases hCell with ⟨rfl,rfl⟩
    simp [entryChanged,subtractPrefix,hc]
  · have hCond : (row=i ∧ j.val ≤ col.val ∧ col.val < c.val+1) ↔
        (row=i ∧ j.val ≤ col.val ∧ col.val < c.val) := by
      constructor
      · rintro ⟨hr,hj,hlt⟩
        have hNe : col.val ≠ c.val := by
          intro heq
          exact hCell ⟨hr,Fin.ext heq⟩
        exact ⟨hr,hj,by omega⟩
      · rintro ⟨hr,hj,hlt⟩
        exact ⟨hr,hj,by omega⟩
    simp only [entryChanged,if_neg hCell,subtractPrefix,hCond]

theorem subtractPrefix_complete {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k)
    (factor : ℂ) (hji : j.val < i.val) (hUpper : PartialUpper j.val A) :
    subtractPrefix A i j factor k=subtractRow A i j factor := by
  ext row col
  by_cases hri : row=i
  · subst row
    by_cases hc : j.val ≤ col.val
    · simp [subtractPrefix,hc,col.isLt,subtractRow,Matrix.updateRow_self,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    · have hcol : col.val < j.val := by omega
      have hi0:=hUpper i col hcol (by omega)
      have hj0:=hUpper j col hcol hcol
      simp [subtractPrefix,hc,subtractRow,Matrix.updateRow_self,Pi.sub_apply,
        Pi.smul_apply,smul_eq_mul,hi0,hj0]
  · simp [subtractPrefix,hri,subtractRow,Matrix.updateRow_ne hri]

end NLAExactPivotDeterminantDraft
