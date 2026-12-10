module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantComplexStoreDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantPreservationDraftWork

@[expose] public section

/-! The prefix is a proof ghost for actual two-cell swaps. No matrix swap is a machine
operation. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft

def swapPrefix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (j p : Fin k)
    (stop : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun row col=>if col.val < stop then swapRows A j p row col else A row col

theorem swapPrefix_initial {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (j p : Fin k) :
    swapPrefix A j p 0=A := by
  ext row col
  simp [swapPrefix]

theorem swapPrefix_current {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j p row col : Fin k) : swapPrefix A j p col.val row col=A row col := by
  simp [swapPrefix]

theorem swapPrefix_next {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j p c : Fin k) (hjp : j ≠ p) :
    entryChanged (entryChanged (swapPrefix A j p c.val) j c
      (swapPrefix A j p c.val p c)) p c (swapPrefix A j p c.val j c)=
        swapPrefix A j p (c.val+1) := by
  rw [swapPrefix_current,swapPrefix_current]
  ext row col
  by_cases hc : col=c
  · subst col
    by_cases hrj : row=j
    · subst row
      simp [entryChanged,swapPrefix,swapRows,hjp]
    · by_cases hrp : row=p
      · subst row
        simp [entryChanged,swapPrefix,swapRows]
      · simp [entryChanged,swapPrefix,swapRows,hrj,hrp,
          Equiv.swap_apply_of_ne_of_ne hrj hrp]
  · have hNe : col.val ≠ c.val := fun heq=>hc (Fin.ext heq)
    have hLt : (col.val < c.val+1) ↔ col.val < c.val := by omega
    simp only [entryChanged,show ¬(row=p ∧ col=c) by tauto,
      show ¬(row=j ∧ col=c) by tauto,if_false,swapPrefix,hLt]

theorem swapPrefix_complete {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (j p : Fin k) :
    swapPrefix A j p k=swapRows A j p := by
  ext row col
  simp [swapPrefix,col.isLt]

end NLAExactPivotDeterminantDraft
