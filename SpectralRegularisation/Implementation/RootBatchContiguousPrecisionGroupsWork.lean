module

public import SpectralRegularisation.Implementation.RootBatchOrderedOccupiedGroupsWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionRunIntervalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.OccupiedGroups
open NLARootBatch.PrecisionGroups
variable {N : ℕ}

def runStart (level : Fin N → ℕ) (g : Fin (groupCount level)) : ℕ :=
  aboveCount level (groupLevel level g)

theorem height_run_start_size (level : Fin N → ℕ) (g : Fin (groupCount level)) :
    height level g = runStart level g + groupSize level g := by
  rw [group_size_filter]
  exact height_split level (groupLevel level g)

theorem height_le_dimension (level : Fin N → ℕ) (g : Fin (groupCount level)) :
    height level g ≤ N := by
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)

theorem in_group_iff_interval (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (i : Fin N) :
    level i = groupLevel level g ↔ runStart level g ≤ i.val ∧ i.val < height level g :=
  level_iff_in_run level descending (groupLevel level g) i

def column (level : Fin N → ℕ) (g : Fin (groupCount level)) (k : Fin (groupSize level g)) : Fin N :=
  ⟨runStart level g + k.val, by
    have split := height_run_start_size level g
    have bounded := height_le_dimension level g
    have small := k.isLt
    omega⟩

theorem column_level (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (k : Fin (groupSize level g)) :
    level (column level g k) = groupLevel level g := by
  apply (in_group_iff_interval level descending g _).mpr
  have split := height_run_start_size level g
  have small := k.isLt
  change runStart level g ≤ runStart level g + k.val ∧ runStart level g + k.val < height level g
  omega

theorem columns_bijective (level : Fin N → ℕ) (descending : Antitone level) :
    Function.Bijective (fun pair : Σ g : Fin (groupCount level), Fin (groupSize level g) =>
      column level pair.1 pair.2) := by
  constructor
  · rintro ⟨g,k⟩ ⟨h,l⟩ eq
    have gl : groupLevel level g = groupLevel level h :=
      (column_level level descending g k).symm.trans
        ((congrArg level eq).trans (column_level level descending h l))
    have gh := group_level_injective level gl
    subst h
    have vals := congrArg Fin.val eq
    have kl : k = l := by
      apply Fin.ext
      change runStart level g + k.val = runStart level g + l.val at vals
      omega
    subst l
    rfl
  · intro i
    let g := groupOf level i
    have member : level i = groupLevel level g := (level_of_group level i).symm
    obtain ⟨lower,upper⟩ := (in_group_iff_interval level descending g i).mp member
    have split := height_run_start_size level g
    let k : Fin (groupSize level g) := ⟨i.val - runStart level g, by omega⟩
    refine ⟨⟨g,k⟩, Fin.ext ?_⟩
    change runStart level g + (i.val - runStart level g) = i.val
    omega

/-- A contiguous block layout supplies exactly the sigma-label bijection
required by GroupPartition, without reordering target labels. -/
def contiguousLabels (level : Fin N → ℕ) (descending : Antitone level) :
    (Σ g : Fin (groupCount level), Fin (groupSize level g)) ≃ Fin N :=
  Equiv.ofBijective (fun pair => column level pair.1 pair.2) (columns_bijective level descending)

theorem contiguous_labels_value (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (k : Fin (groupSize level g)) :
    (contiguousLabels level descending ⟨g,k⟩).val = runStart level g + k.val := rfl

end NLARootBatch.OccupiedGroups
end
