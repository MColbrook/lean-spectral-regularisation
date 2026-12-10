module

public import SpectralRegularisation.Implementation.RootBatchAntitonePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
variable {N : ℕ}

def aboveCount (level : Fin N → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => b < level i)).card
def equalCount (level : Fin N → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => level i = b)).card
def thresholdCount (level : Fin N → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => b ≤ level i)).card

theorem height_split (level : Fin N → ℕ) (b : ℕ) :
    thresholdCount level b = aboveCount level b + equalCount level b := by
  classical
  have disjoint : Disjoint (Finset.univ.filter (fun i : Fin N => b < level i))
      (Finset.univ.filter (fun i : Fin N => level i = b)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have bigger := (Finset.mem_filter.mp hi).2
    have same := (Finset.mem_filter.mp hj).2
    omega
  have union : (Finset.univ.filter (fun i : Fin N => b < level i)) ∪
      (Finset.univ.filter (fun i : Fin N => level i = b)) =
      Finset.univ.filter (fun i : Fin N => b ≤ level i) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  unfold thresholdCount aboveCount equalCount
  rw [←union, Finset.card_union_of_disjoint disjoint]

/-- Equal precisions occupy the contiguous run between the strictly-higher
prefix and the weak-threshold prefix of the sorted reference array. -/
theorem level_iff_in_run (level : Fin N → ℕ) (descending : Antitone level) (b : ℕ) (i : Fin N) :
    level i = b ↔ aboveCount level b ≤ i.val ∧ i.val < thresholdCount level b := by
  have weak := threshold_iff_before_height level descending b i
  have strict := threshold_iff_before_height level descending (b+1) i
  simp only [Nat.add_one_le_iff] at strict
  change b ≤ level i ↔ i.val < thresholdCount level b at weak
  change b < level i ↔ i.val < aboveCount level b at strict
  omega

end NLARootBatch.PrecisionGroups
end
