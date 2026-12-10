module

public import SpectralRegularisation.Implementation.RootBatchMarkedListWork

@[expose] public section

/-! The on-line gather retains each label once, in scan order, and
stops copying once m slots have been filled. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

def labels (flag : ℕ→Bool) (m j : ℕ) : List ℕ := ((List.range j).filter flag).take m

theorem labels_bound (flag : ℕ→Bool) (m j : ℕ) : (labels flag m j).length≤m:=by simp [labels]

theorem label_lt (flag : ℕ→Bool) (m j i : ℕ) (mem : i∈labels flag m j) : i<j := by
  exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take mem)).1

theorem label_flag (flag : ℕ→Bool) (m j i : ℕ) (mem : i∈labels flag m j) : flag i=true := by
  exact (List.mem_filter.mp (List.mem_of_mem_take mem)).2

theorem labels_yes (flag : ℕ→Bool) {m j : ℕ} (free : (labels flag m j).length<m) (marked : flag j=true) :
    labels flag m (j+1)=labels flag m j++[j] := by
  let old:=(List.range j).filter flag
  have small : old.length<m:=by
    simp only [labels,List.length_take] at free
    change min m old.length<m at free
    omega
  unfold labels
  simp only [List.range_succ,List.filter_append,List.filter_cons_of_pos marked,List.filter_nil]
  change (old++[j]).take m=old.take m++[j]
  rw [List.take_of_length_le (by simpa using small),List.take_of_length_le small.le]

theorem labels_no (flag : ℕ→Bool) {m j : ℕ} (skip : ¬((labels flag m j).length<m ∧ flag j=true)) :
    labels flag m (j+1)=labels flag m j := by
  unfold labels
  simp only [List.range_succ,List.filter_append]
  by_cases q : flag j=true
  · simp only [List.filter_cons_of_pos q,List.filter_nil]
    let old:=(List.range j).filter flag
    have full : m≤old.length:=by
      by_contra ht
      have small : old.length<m:=by omega
      exact skip ⟨by simp [labels,old] at small ⊢;omega,q⟩
    exact List.take_append_of_le_length full
  · simp [q]

end NLARootBatch.Gather
end
