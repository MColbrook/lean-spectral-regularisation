module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellKeysWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortBankTagWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLAFastL1Record NLAFastL1RecordMemory

def levelHeapBase (base n:ℕ):ℕ:=base+6*n
def levelStorageWords (n:ℕ):ℕ:=6*n+2*2^Nat.clog 2 (n+1)
def levelSortedBase (base n:ℕ) (mem:ℕ→ℝ):ℕ:=if mem (levelHeapBase base n)=0 then base else base+3*n
structure StoredSpatialLevel {n:ℕ} (x:Fin n→ℂ) (h base:ℕ) (mem:ℕ→ℝ):Prop where
  tag : mem (levelHeapBase base n)=0 ∨ mem (levelHeapBase base n)=1
  rows : ReadsRows mem (levelSortedBase base n mem) (sortedCells x h)
  tree : HeapKeys (Nat.clog 2 (n+1)) (levelHeapBase base n) (paddedCellKeys x h) mem

theorem StoredSpatialLevel.transport {n:ℕ} {x:Fin n→ℂ} {h base:ℕ} {a f:ℕ→ℝ}
    (stored:StoredSpatialLevel x h base a)
    (same:∀ j,base≤j → j<base+levelStorageWords n → f j=a j):
    StoredSpatialLevel x h base f:=by
  let H:=Nat.clog 2 (n+1)
  let P:ℕ:=2^H
  let B:=levelHeapBase base n
  have positive:0<P:=by dsimp [P];positivity
  have keep(j:ℕ)(lo:base≤j)(hi:j<B+2*P):f j=a j:=same j lo (by dsimp [B,levelHeapBase,P,H,levelStorageWords] at hi ⊢;omega)
  have tag:f B=a B:=keep B (Nat.le_add_right _ _) (by omega)
  have sorted:levelSortedBase base n f=levelSortedBase base n a:=by
    unfold levelSortedBase;rw [show f (levelHeapBase base n)=a (levelHeapBase base n) from tag]
  have low:base≤levelSortedBase base n a:=by unfold levelSortedBase;split <;> omega
  have cap:levelSortedBase base n a+3*n≤B:=by
    by_cases test:a (levelHeapBase base n)=0
    · rw [levelSortedBase,if_pos test];change base+3*n≤base+6*n;omega
    · rw [levelSortedBase,if_neg test];change base+3*n+3*n≤base+6*n;omega
  refine ⟨?_,?_,?_⟩
  · change f B=0 ∨ f B=1;rw [tag];exact stored.tag
  · rw [sorted]
    apply read_rows_of_records
    intro j hj
    have known:=NLARootBatch.PrecisionGroups.read_stored_row a _ _ j hj stored.rows
    have fit:j<n:=by simpa [sorted_cells_length] using hj
    apply Eq.trans _ known;unfold readRecord
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  · intro k hk j hj;change f (B+(2^k+j))=_
    have up:2^k≤P:=Nat.pow_le_pow_right (by decide) hk
    have remain:base≤B:=Nat.le_add_right _ _
    rw [keep _ (by omega) (by omega)]
    exact stored.tree k hk j hj
end NLARootBatch.MomentGeometry
end
