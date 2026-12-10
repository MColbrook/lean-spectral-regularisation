module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups

/-- For an antitone reference precision list, a threshold set is exactly
an initial segment. Thus its cardinality is the triangular block height. -/
theorem threshold_iff_before_height {N : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (threshold : ℕ) (i : Fin N) :
    threshold ≤ level i ↔ i.val < (Finset.univ.filter (fun k : Fin N => threshold ≤ level k)).card := by
  classical
  let S := Finset.univ.filter (fun k : Fin N => threshold ≤ level k)
  constructor
  · intro hi
    have subset : Finset.Iic i ⊆ S := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans (descending (Finset.mem_Iic.mp hk))⟩
    have count := Finset.card_le_card subset
    have count' : i.val + 1 ≤ S.card := by simpa only [Fin.card_Iic] using count
    change i.val < S.card
    omega
  · intro before
    by_contra no
    have subset : S ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra reverse
      have ordered : i ≤ k := le_of_not_gt reverse
      exact no ((Finset.mem_filter.mp hk).2.trans (descending ordered))
    have count := Finset.card_le_card subset
    rw [Fin.card_Iio] at count
    change i.val < S.card at before
    omega

end NLARootBatch.PrecisionGroups
end
