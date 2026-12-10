module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
def numericWidth (n r l : ℕ) (port : ℕ) : ℕ :=
  if port=194061 then 2*n else if port=194062 then 2*(n*r) else if port=194063 then 2*(r*l)
  else if port=194064 then 2*(n*l) else n
theorem gather_size_congr {p q : ℕ→ℕ} (xs : List Field) (agree : ∀ x∈xs,p x.2=q x.2) :
    gatherSize p xs = gatherSize q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gatherSize,gatherSize,agree _ (List.mem_cons_self ..),ih (fun z hz=>agree z (List.mem_cons_of_mem _ hz))]
theorem published_offset_congr {p q : ℕ→ℕ} (k : ℕ) (xs : List Field) (agree : ∀ x∈xs,p x.2=q x.2) :
    publishedOffset p k xs = publishedOffset q k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1=k
    · simp [publishedOffset,h]
    · simp only [publishedOffset,if_neg h,agree _ (List.mem_cons_self ..),
        ih (fun z hz=>agree z (List.mem_cons_of_mem _ hz))]
theorem compact_field_ports :
    ∀ x∈compactFields,20 ≤ x.1 ∧ 20 ≤ x.2 ∧ x.2 ≠ 194074 ∧
      x.1 ∉ ([194061,194062,194063,194064,194070,194071,194072,194074] : List ℕ) := by decide +kernel
end NLARootBatch.RankStorage
end
