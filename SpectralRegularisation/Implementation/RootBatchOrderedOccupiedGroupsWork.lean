module

public import SpectralRegularisation.Implementation.RootBatchOccupiedPrecisionGroupsWork
public import SpectralRegularisation.Implementation.RootBatchAntitonePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.OccupiedGroups
variable {N : ℕ}

theorem group_level_descending (level : Fin N → ℕ) : StrictAnti (groupLevel level) := by
  intro g h order
  change (occupied level).orderEmbOfFin rfl (Fin.rev h) <
    (occupied level).orderEmbOfFin rfl (Fin.rev g)
  exact ((occupied level).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr order)

theorem group_eq_iff (level : Fin N → ℕ) (i : Fin N) (g : Fin (groupCount level)) :
    groupOf level i = g ↔ level i = groupLevel level g := by
  constructor
  · intro eq
    rw [←eq]
    exact (level_of_group level i).symm
  · intro eq
    apply group_level_injective level
    rw [level_of_group, eq]

theorem group_size_filter (level : Fin N → ℕ) (g : Fin (groupCount level)) :
    groupSize level g = (Finset.univ.filter (fun i : Fin N => level i = groupLevel level g)).card := by
  classical
  simp only [groupSize, Fintype.card_subtype, group_eq_iff]

theorem count_le_level_range (level : Fin N → ℕ) (M : ℕ) (bounded : ∀ i, level i ≤ M) :
    groupCount level ≤ M+1 := by
  classical
  have subset : occupied level ⊆ Finset.range (M+1) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded i))
  exact (Finset.card_le_card subset).trans_eq (Finset.card_range (M+1))

def height (level : Fin N → ℕ) (g : Fin (groupCount level)) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => groupLevel level g ≤ level i)).card

def start (level : Fin N → ℕ) (g : Fin (groupCount level)) : ℕ :=
  height level g - groupSize level g

theorem labels_below_height (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (k : Fin (groupSize level g)) :
    (labels level ⟨g,k⟩).val < height level g := by
  apply (NLARootBatch.PrecisionGroups.threshold_iff_before_height level descending
    (groupLevel level g) (labels level ⟨g,k⟩)).mp
  exact (labels_level level g k).ge

theorem total_bit_precision (level : Fin N → ℕ) :
    ∑ g : Fin (groupCount level), groupSize level g * 2^(groupLevel level g) =
      ∑ i : Fin N, 2^(level i) := by
  classical
  have sum := (labels level).sum_comp (fun i : Fin N => (2 : ℕ)^(level i))
  rw [Fintype.sum_sigma] at sum
  simp_rw [labels_level] at sum
  simpa using sum

end NLARootBatch.OccupiedGroups
end
