module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceMeaningWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapAllocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory
def collectOccupiedCell:=sequenceProgram findCellRange appendCellLabels

theorem collect_occupied_cell {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rad:∀ i,‖x i‖≤2) (valid:inGrid h I) (key:a.registers 190361=(cellCode h I:ℝ))
    (depth:a.indices 180012=Nat.clog 2 (n+1)) (P:a.indices 190365=2^Nat.clog 2 (n+1))
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (span:a.indices 114352+3*n≤a.indices 31)
    (heap:HeapKeys (Nat.clog 2 (n+1)) (a.indices 190362) (paddedCellKeys x h) a.memory):
    ∃ t f l u,execute collectOccupiedCell t a=some f ∧ Halted collectOccupiedCell f ∧
      t≤16*Nat.clog 2 (n+1)+11*(u-l)+32 ∧ f.indices 31=a.indices 31+(u-l) ∧
      CellSlice x h I l u (a.indices 31) f.memory ∧ f.indices 190436=l ∧ f.indices 190360=u ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+(u-l)≤y → f.memory y=a.memory y):=by
  let H:=Nat.clog 2 (n+1)
  have enough:n<2^H:=(padded_leaf_count n).1
  have sentinel:(cellCode h I:ℝ)+1≤paddedCellKeys x h n:=by
    have stop:¬n<(sortedCells x h).length:=by simp [sorted_cells_length]
    rw [paddedCellKeys,dif_neg stop];exact cell_key_under_sentinel valid
  obtain ⟨v,s,first,hs,sc,mm,ordered,below,classify,ix,_⟩:=find_cell_range a pc H n (paddedCellKeys x h) (cellCode h I) key depth P heap
    (padded_keys_sorted x h rad) enough sentinel (by intro i hi;obtain ⟨k,hk,_⟩:=padded_keys_integral x h i hi;exact ⟨_,hk⟩)
  let e:={s with pc:=0}
  have em:e.memory=a.memory:=mm
  have base:e.indices 31=a.indices 31:=ix 31 (by decide) (by decide) (by decide)
  have map:e.indices 114352=a.indices 114352:=ix 114352 (by decide) (by decide) (by decide)
  let l:=s.indices 190436
  let u:=s.indices 190360
  have room:e.indices 114352+3*e.indices 190360≤e.indices 31:=by rw [map,base];change a.indices 114352+3*u≤_;omega
  obtain ⟨w,f,gather,hf,cost,final,_,labels,away,fi,_⟩:=append_cell_labels e rfl room ordered
  have sl:CellSlice x h I l u (a.indices 31) f.memory:=by
    refine ⟨ordered,below,?_,?_⟩
    · intro j;exact (classify j.val j.isLt).trans (sorted_key_matches x h I j rad valid)
    · intro j lo up
      have j0:j.val-l<u-l:=by omega
      have v0:=labels (j.val-l) j0
      rw [base,map,em] at v0
      change f.memory (a.indices 31+(j.val-l))=a.memory (a.indices 114352+3*(l+(j.val-l))+2) at v0
      rw [Nat.add_sub_of_le lo] at v0
      exact v0.trans (sorted_original_label x h _ _ rows j)
  refine ⟨_,_,l,u,execute_sequence _ _ _ _ _ _ _ first hs gather,halted_sequence _ _ _ hf,?_,?_,sl,fi 190436 (by decide),fi 190360 (by decide),?_⟩
  · change v+1+w≤_;change w≤11*(u-l)+9 at cost;omega
  · change f.indices 31=_;rw [final,base]
  · intro y guard;exact (away y (by rw [base];exact guard)).trans (congrFun em y)
end NLARootBatch.MomentGeometry
end
