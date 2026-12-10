module

public import SpectralRegularisation.Implementation.FastL1TreePrefixMathWork

@[expose] public section

/-! Two monotone sweep counters implement complete equal-key groups:
every record with key at most the current query key is inserted first.
These sets describe executed history, not a supplied raw-input oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepPrefixMath
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1KeyLabelOrder

def inserted (labels : ℕ → ℕ) (k : ℕ) : Finset ℕ:=(Finset.range k).image labels

def keyPrefix (xs : List Record) (labels : ℕ → ℕ) (threshold : ℝ) : Finset ℕ:=
  ((Finset.range xs.length).filter (fun j=>key (xs.getD j defaultRecord) ≤ threshold)).image labels

theorem inserted_zero (labels : ℕ → ℕ) : inserted labels 0=∅:=by simp [inserted]

theorem inserted_succ (labels : ℕ → ℕ) (k : ℕ) : inserted labels (k+1)=insert (labels k) (inserted labels k) := by
  ext q
  constructor
  · intro hq
    obtain ⟨j,hj,hEq⟩:=Finset.mem_image.mp hq
    have hjk : j<k+1:=Finset.mem_range.mp hj
    by_cases hJ : j=k
    · apply Finset.mem_insert.mpr
      left
      simpa only [hJ] using hEq.symm
    · apply Finset.mem_insert.mpr
      right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hEq⟩
  · intro hq
    rcases Finset.mem_insert.mp hq with hEq|hq
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),hEq.symm⟩
    · obtain ⟨j,hj,hEq⟩:=Finset.mem_image.mp hq
      have hjk : j<k:=Finset.mem_range.mp hj
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hEq⟩

theorem prefix_complete (xs : List Record) (labels : ℕ → ℕ) (threshold : ℝ) (k : ℕ)
    (hOrder : xs.Pairwise Earlier) (hk : k ≤ xs.length)
    (hIncluded : ∀ j,j<k → key (xs.getD j defaultRecord) ≤ threshold)
    (hStop : k=xs.length ∨ threshold<key (xs.getD k defaultRecord)) :
    inserted labels k=keyPrefix xs labels threshold := by
  ext q
  constructor
  · intro hq
    obtain ⟨j,hj,hLabel⟩:=Finset.mem_image.mp hq
    have hjk : j<k:=Finset.mem_range.mp hj
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hIncluded j hjk⟩,hLabel⟩
  · intro hq
    obtain ⟨j,hj,hLabel⟩:=Finset.mem_image.mp hq
    obtain ⟨hjRange,hKey⟩:=Finset.mem_filter.mp hj
    have hjn : j<xs.length:=Finset.mem_range.mp hjRange
    have hjk : j<k:=by
      by_contra hNot
      rcases hStop with hEnd|hAbove
      · omega
      · have hkn : k<xs.length:=by omega
        have hMono:=NLAFastL1TreePrefixMath.key_mono xs hOrder k j hkn hjn (by omega)
        linarith
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjk,hLabel⟩

theorem included_insert (xs : List Record) (threshold : ℝ) (k : ℕ)
    (hIncluded : ∀ j,j<k → key (xs.getD j defaultRecord) ≤ threshold)
    (hNext : key (xs.getD k defaultRecord) ≤ threshold) :
    ∀ j,j<k+1 → key (xs.getD j defaultRecord) ≤ threshold := by
  intro j hj
  by_cases hEq : j=k
  · simpa only [hEq] using hNext
  · exact hIncluded j (by omega)

theorem included_mono (xs : List Record) (oldThreshold newThreshold : ℝ) (k : ℕ)
    (hIncluded : ∀ j,j<k → key (xs.getD j defaultRecord) ≤ oldThreshold)
    (hThreshold : oldThreshold ≤ newThreshold) :
    ∀ j,j<k → key (xs.getD j defaultRecord) ≤ newThreshold :=
  fun j hj=>(hIncluded j hj).trans hThreshold

end NLAFastL1SweepPrefixMath
end
