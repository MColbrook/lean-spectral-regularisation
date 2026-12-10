module

public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.OccupiedGroups
open NLARootBatch.PrecisionGroups
variable {N : ℕ}

theorem weak_threshold_group_rank (level : Fin N → ℕ) (g : Fin (groupCount level)) (i : Fin N) :
    groupLevel level g ≤ level i ↔ groupOf level i ≤ g := by
  constructor
  · intro bounded
    by_contra no
    have order : g < groupOf level i := lt_of_not_ge no
    have wrong := group_level_descending level order
    rw [level_of_group] at wrong
    exact (not_lt_of_ge bounded) wrong
  · intro bounded
    have order := (group_level_descending level).antitone bounded
    simpa only [level_of_group] using order

theorem strict_threshold_group_rank (level : Fin N → ℕ) (g : Fin (groupCount level)) (i : Fin N) :
    groupLevel level g < level i ↔ groupOf level i < g := by
  constructor
  · intro bounded
    by_contra no
    have order : g ≤ groupOf level i := le_of_not_gt no
    have wrong := (group_level_descending level).antitone order
    rw [level_of_group] at wrong
    exact (not_le_of_gt bounded) wrong
  · intro bounded
    have order := group_level_descending level bounded
    simpa only [level_of_group] using order

theorem first_run_start (level : Fin N → ℕ) (nonempty : 0 < groupCount level) :
    runStart level ⟨0,nonempty⟩ = 0 := by
  classical
  unfold runStart aboveCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i mem
  have wrong := (strict_threshold_group_rank level ⟨0,nonempty⟩ i).mp (Finset.mem_filter.mp mem).2
  exact (Nat.not_lt_zero _) wrong

theorem next_run_start (level : Fin N → ℕ) (g : ℕ) (next : g+1 < groupCount level) :
    runStart level ⟨g+1,next⟩ = height level ⟨g,by omega⟩ := by
  classical
  unfold runStart aboveCount height
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [strict_threshold_group_rank,weak_threshold_group_rank]
  change (groupOf level i).val < g+1 ↔ (groupOf level i).val ≤ g
  omega

theorem last_run_height (level : Fin N → ℕ) (nonempty : 0 < groupCount level) :
    height level ⟨groupCount level-1,by omega⟩ = N := by
  classical
  unfold height
  have all : Finset.univ.filter (fun i : Fin N =>
      groupLevel level ⟨groupCount level-1,by omega⟩ ≤ level i) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro i _
    apply (weak_threshold_group_rank level _ i).mpr
    change (groupOf level i).val ≤ groupCount level-1
    have bound := (groupOf level i).isLt
    omega
  rw [all]
  exact Fintype.card_fin N

theorem nonempty_groups (level : Fin N → ℕ) (dimension : 0 < N) : 0 < groupCount level := by
  have bound := (groupOf level ⟨0,dimension⟩).isLt
  omega

end NLARootBatch.OccupiedGroups
end
