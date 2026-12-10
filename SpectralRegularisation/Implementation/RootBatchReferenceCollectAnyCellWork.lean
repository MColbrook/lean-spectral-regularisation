module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceMeaningWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapAllocationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSafeLookupCodeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCollectOccupiedCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory


theorem collect_any_cell {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rad:∀ i,‖x i‖≤2) (key:a.registers 190361=(lookupCode h I:ℝ))
    (depth:a.indices 180012=Nat.clog 2 (n+1)) (P:a.indices 190365=2^Nat.clog 2 (n+1))
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (span:a.indices 114352+3*n≤a.indices 31)
    (heap:HeapKeys (Nat.clog 2 (n+1)) (a.indices 190362) (paddedCellKeys x h) a.memory):
    ∃ t f l u,execute collectOccupiedCell t a=some f ∧ Halted collectOccupiedCell f ∧
      t≤16*Nat.clog 2 (n+1)+11*(u-l)+32 ∧ f.indices 31=a.indices 31+(u-l) ∧
      CellSlice x h I l u (a.indices 31) f.memory ∧ f.indices 190436=l ∧ f.indices 190360=u ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+(u-l)≤y → f.memory y=a.memory y) ∧
      (∀ j,j∉heapChanges → j∉[31,180012,181220,183048,190438,190436,190485,190486,190487,190488] → f.indices j=a.indices j) ∧
      ∀ j,j∉[190361,190363,190438,190486] → f.registers j=a.registers j:=by
  let H:=Nat.clog 2 (n+1)
  have enough:n<2^H:=(padded_leaf_count n).1
  have sentinel:(lookupCode h I:ℝ)+1≤paddedCellKeys x h n:=by
    have stop:¬n<(sortedCells x h).length:=by simp [sorted_cells_length]
    rw [paddedCellKeys,dif_neg stop];exact lookup_code_cut h I
  obtain ⟨v,s,first,hs,sc,mm,ordered,below,classify,ix,rx⟩:=find_cell_range a pc H n (paddedCellKeys x h) (lookupCode h I) key depth P heap
    (padded_keys_sorted x h rad) enough sentinel (by intro i hi;obtain ⟨k,hk,_⟩:=padded_keys_integral x h i hi;exact ⟨_,hk⟩)
  let e:={s with pc:=0}
  have em:e.memory=a.memory:=mm
  have base:e.indices 31=a.indices 31:=ix 31 (by decide) (by decide) (by decide)
  have map:e.indices 114352=a.indices 114352:=ix 114352 (by decide) (by decide) (by decide)
  let l:=s.indices 190436
  let u:=s.indices 190360
  have room:e.indices 114352+3*e.indices 190360≤e.indices 31:=by rw [map,base];change a.indices 114352+3*u≤_;omega
  obtain ⟨w,f,gather,hf,cost,final,_,labels,away,fi,fr⟩:=append_cell_labels e rfl room ordered
  have sl:CellSlice x h I l u (a.indices 31) f.memory:=by
    refine ⟨ordered,below,?_,?_⟩
    · intro j;exact (classify j.val j.isLt).trans (lookup_code_matches x h I j rad)
    · intro j lo up
      have j0:j.val-l<u-l:=by omega
      have v0:=labels (j.val-l) j0
      rw [base,map,em] at v0
      change f.memory (a.indices 31+(j.val-l))=a.memory (a.indices 114352+3*(l+(j.val-l))+2) at v0
      rw [Nat.add_sub_of_le lo] at v0
      exact v0.trans (sorted_original_label x h _ _ rows j)
  refine ⟨_,_,l,u,execute_sequence _ _ _ _ _ _ _ first hs gather,halted_sequence _ _ _ hf,?_,?_,sl,fi 190436 (by decide),fi 190360 (by decide),?_,?_,?_⟩
  · change v+1+w≤_;change w≤11*(u-l)+9 at cost;omega
  · change f.indices 31=_;rw [final,base]
  · intro y guard;exact (away y (by rw [base];exact guard)).trans (congrFun em y)
  · intro j h0 hs
    have ht:j∉[31,180012,181220,183048,190485,190486,190487,190488]:=by simp at *;tauto
    have k0:j≠190438:=by intro eq;subst j;exact hs (by decide)
    have k1:j≠190436:=by intro eq;subst j;exact hs (by decide)
    exact (fi j ht).trans (ix j h0 k0 k1)
  · intro j h0
    simp at h0
    exact (fr j (by tauto)).trans (rx j (by tauto) (by tauto) (by tauto))
end NLARootBatch.MomentGeometry
end
