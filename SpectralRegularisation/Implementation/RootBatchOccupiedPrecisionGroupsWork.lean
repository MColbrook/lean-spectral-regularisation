module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.OccupiedGroups

variable {N : ℕ}
def occupied (level : Fin N → ℕ) : Finset ℕ := Finset.univ.image level
def groupCount (level : Fin N → ℕ) : ℕ := (occupied level).card
def levelEquiv (level : Fin N → ℕ) : Fin (groupCount level) ≃ (occupied level) :=
  ((occupied level).orderIsoOfFin rfl).toEquiv
def groupLevel (level : Fin N → ℕ) (g : Fin (groupCount level)) : ℕ :=
  (levelEquiv level (Fin.rev g)).val
def groupOf (level : Fin N → ℕ) (i : Fin N) : Fin (groupCount level) :=
  Fin.rev ((levelEquiv level).symm ⟨level i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

theorem level_of_group (level : Fin N → ℕ) (i : Fin N) :
    groupLevel level (groupOf level i) = level i := by
  simp [groupLevel, groupOf]

theorem group_level_injective (level : Fin N → ℕ) : Function.Injective (groupLevel level) := by
  intro g h eq
  have same : levelEquiv level (Fin.rev g) = levelEquiv level (Fin.rev h) := Subtype.ext eq
  have rev := (levelEquiv level).injective same
  simpa using congrArg Fin.rev rev

theorem group_surjective (level : Fin N → ℕ) : Function.Surjective (groupOf level) := by
  intro g
  have mem := (levelEquiv level (Fin.rev g)).property
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp mem
  refine ⟨i, group_level_injective level ?_⟩
  rw [level_of_group]
  exact hi

def groupSize (level : Fin N → ℕ) (g : Fin (groupCount level)) : ℕ :=
  Fintype.card {i : Fin N // groupOf level i = g}

/-- Explicit finite-fiber equivalences certify that every original label
occurs once in exactly one occupied precision group. -/
def labels (level : Fin N → ℕ) :
    (Σ g : Fin (groupCount level), Fin (groupSize level g)) ≃ Fin N :=
  (Equiv.sigmaCongrRight (fun g => (Fintype.equivFin {i : Fin N // groupOf level i = g}).symm)).trans
    (Equiv.sigmaFiberEquiv (groupOf level))

theorem group_size_positive (level : Fin N → ℕ) (g : Fin (groupCount level)) :
    0 < groupSize level g := by
  obtain ⟨i, hi⟩ := group_surjective level g
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

theorem labels_group (level : Fin N → ℕ) (g : Fin (groupCount level))
    (k : Fin (groupSize level g)) : groupOf level (labels level ⟨g,k⟩) = g := by
  exact ((Fintype.equivFin {i : Fin N // groupOf level i = g}).symm k).property

theorem labels_level (level : Fin N → ℕ) (g : Fin (groupCount level))
    (k : Fin (groupSize level g)) : level (labels level ⟨g,k⟩) = groupLevel level g := by
  rw [←level_of_group level (labels level ⟨g,k⟩), labels_group]

theorem total_size (level : Fin N → ℕ) : ∑ g : Fin (groupCount level), groupSize level g = N := by
  have card := Fintype.card_congr (labels level)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using card

theorem count_le_dimension (level : Fin N → ℕ) : groupCount level ≤ N := by
  classical
  calc
    _ = ∑ _ : Fin (groupCount level), 1 := by simp
    _ ≤ ∑ g : Fin (groupCount level), groupSize level g :=
      Finset.sum_le_sum (fun g _ => group_size_positive level g)
    _ = N := total_size level

end NLARootBatch.OccupiedGroups
end
