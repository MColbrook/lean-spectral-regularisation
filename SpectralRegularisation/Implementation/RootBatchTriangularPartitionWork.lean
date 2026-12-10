module

public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

/-- The occupied source rows partition the permutation used by the triangular
factorization. The stored entries represent R/4, and source columns in
this group occur before its triangular height. -/
structure GroupPartition (a : MachineState) (left : Bool) (N count : ℕ)
    (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (R : Matrix (Fin N) (Fin N) ℂ) (y : Fin N→ℂ) where
  labels : (Σ j : Fin count,Fin (gs j.val).size) ≃ Fin N
  column : ∀ j k,(labels ⟨j,k⟩).val<(gs j.val).height
  upper : ∀ i k : Fin N,k.val < i.val → R i k=0
  table : ∀ j : Fin count,∀ i : Fin N,i.val<(gs j.val).height → ∀ k : Fin (gs j.val).size,
    4*groupEntry (gs j.val).triangle i.val k.val=R i (labels ⟨j,k⟩)
  source : ∀ j : Fin count,∀ k : Fin (gs j.val).size,
    originalTerm (storedScene (groupAt a j.val) (q j.val)) left k.val/((gs j.val).target-(gs j.val).poles k.val)=y (labels ⟨j,k⟩)

theorem GroupPartition.block {a : MachineState} {left : Bool} {N count : ℕ}
    {gs : ℕ→SelectedGroup} {q : ℕ→ℕ→ℕ} {R : Matrix (Fin N) (Fin N) ℂ} {y : Fin N→ℂ}
    (h : GroupPartition a left N count gs q R y) (j : Fin count) (i : Fin N) :
    frozenValues a left gs q j.val i.val=∑ k : Fin (gs j.val).size,R i (h.labels ⟨j,k⟩)*y (h.labels ⟨j,k⟩) :=by
  classical
  by_cases active : i.val<(gs j.val).height
  · rw [frozenValues,if_pos active]
    unfold SelectedGroup.value referenceDot
    rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    rw [←mul_assoc,h.table j i active k]
    exact congrArg (fun z : ℂ=>R i (h.labels ⟨j,k⟩)*z) (h.source j k)
  · rw [frozenValues,if_neg active]
    symm;apply Finset.sum_eq_zero;intro k _
    have below:=h.column j k
    rw [h.upper i (h.labels ⟨j,k⟩) (by omega),zero_mul]

theorem GroupPartition.sum {a : MachineState} {left : Bool} {N count : ℕ}
    {gs : ℕ→SelectedGroup} {q : ℕ→ℕ→ℕ} {R : Matrix (Fin N) (Fin N) ℂ} {y : Fin N→ℂ}
    (h : GroupPartition a left N count gs q R y) (i : Fin N) :
    blockPrefix (frozenValues a left gs q) count i.val=∑ k : Fin N,R i k*y k :=by
  classical
  unfold blockPrefix;rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin count,∑ k : Fin (gs j.val).size,R i (h.labels ⟨j,k⟩)*y (h.labels ⟨j,k⟩):=
      Finset.sum_congr rfl (fun j _=>h.block j i)
    _ = ∑ x : (Σ j : Fin count,Fin (gs j.val).size),R i (h.labels x)*y (h.labels x):=by rw [Fintype.sum_sigma]
    _ = _:=h.labels.sum_comp (fun k=>R i k*y k)
end NLARootBatch.Packed
end
