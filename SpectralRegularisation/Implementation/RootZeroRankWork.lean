module

/- Exact ordered-root rank fidelity for the ghost zero/nonzero split.
   Reuses Mathlib's finite interval cardinalities and uniqueness of the
   increasing finset enumeration. No finite set or root index is machine input. -/
public import SpectralRegularisation.Implementation.RootZeroSplitWork
public import SpectralRegularisation.Implementation.HullRadiusCompletionWork
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section
namespace NLARootZeroRank
open NLARootZeroSplit NLAHullRadiusCompletion

theorem root_zero_before_count {m : ℕ} (z : Fin m → ℂ)
    (hOrder : Monotone (fun i => ‖z i‖)) (i : Fin m) (hi : i.val < zeroCount z) : z i=0 := by
  classical
  by_contra hNonzero
  have hSubset : zeroIndices z ⊆ Finset.Iio i := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply lt_of_not_ge
    intro hij
    have hNorm := hOrder hij
    change ‖z i‖ ≤ ‖z j‖ at hNorm
    rw [(zeroIndices_mem z j).mp hj,norm_zero] at hNorm
    exact (not_le_of_gt (norm_pos_iff.mpr hNonzero)) hNorm
  have hCard : zeroCount z ≤ i.val := by
    simpa only [zeroCount,Fin.card_Iio] using Finset.card_le_card hSubset
  omega

theorem root_nonzero_after_count {m : ℕ} (z : Fin m → ℂ)
    (hOrder : Monotone (fun i => ‖z i‖)) (i : Fin m) (hi : zeroCount z ≤ i.val) : z i≠0 := by
  classical
  intro hZero
  have hSubset : Finset.Iic i ⊆ zeroIndices z := by
    intro j hj
    apply (zeroIndices_mem z j).mpr
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hZero,norm_zero] using hOrder (Finset.mem_Iic.mp hj)
  have hCard : i.val+1 ≤ zeroCount z := by
    simpa only [zeroCount,Fin.card_Iic] using Finset.card_le_card hSubset
  omega

theorem root_zero_iff_before_count {m : ℕ} (z : Fin m → ℂ)
    (hOrder : Monotone (fun i => ‖z i‖)) (i : Fin m) : z i=0 ↔ i.val < zeroCount z := by
  constructor
  · intro hz
    by_contra hi
    exact root_nonzero_after_count z hOrder i (by omega) hz
  · exact root_zero_before_count z hOrder i

theorem positive_index_value {m : ℕ} (z : Fin m → ℂ)
    (hOrder : Monotone (fun i => ‖z i‖)) (j : Fin (nonzeroIndices z).card) :
    ((nonzeroIndices z).orderEmbOfFin rfl j).val=zeroCount z+j.val := by
  classical
  let f : Fin (nonzeroIndices z).card → Fin m := fun q =>
    ⟨zeroCount z+q.val,by have h := count_balance z;have hq := q.isLt;omega⟩
  have hMem : ∀ q, f q ∈ nonzeroIndices z := by
    intro q
    apply (nonzeroIndices_mem z _).mpr
    exact root_nonzero_after_count z hOrder (f q) (by dsimp [f];omega)
  have hMono : StrictMono f := by
    intro a b hab
    change zeroCount z+a.val < zeroCount z+b.val
    exact Nat.add_lt_add_left hab _
  have hEq : f=(nonzeroIndices z).orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl hMem hMono
  exact (congrArg (fun g => (g j).val) hEq).symm

theorem joinedRadius_eq_ordered_norm {m : ℕ} (z : Fin m → ℂ)
    (hOrder : Monotone (fun i => ‖z i‖)) (i : Fin m) :
    joinedRadius (zeroCount z) (positiveRoots z) i.val=‖z i‖ := by
  by_cases hi : i.val < zeroCount z
  · rw [joinedRadius,ite_eq_left hi,root_zero_before_count z hOrder i hi,norm_zero]
  · have hBound : i.val-zeroCount z < (nonzeroIndices z).card := by
      have h := count_balance z
      have him := i.isLt
      omega
    let j : Fin (nonzeroIndices z).card := ⟨i.val-zeroCount z,hBound⟩
    have hIndex : (nonzeroIndices z).orderEmbOfFin rfl j=i := by
      apply Fin.ext
      rw [positive_index_value z hOrder j]
      dsimp [j]
      omega
    simp only [joinedRadius,ite_eq_right hi,dite_eq_left hBound]
    change ‖z ((nonzeroIndices z).orderEmbOfFin rfl j)‖=‖z i‖
    rw [hIndex]

end NLARootZeroRank
end
