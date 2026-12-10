module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredSpatialLevelWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualSortedIndexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open NLAFastL1Record NLAFastL1RecordMemory

def deriveBankBase:List Assignment:=[.literal 190459 6,.mul 190459 190459 114310,.sub 114311 190362 190459]
def closeSpatialLevel:=sequenceProgram (program deriveBankBase) storeSortBankTag
theorem close_spatial_level {n:ℕ} (x:Fin n→ℂ) (h base:ℕ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 114310=n) (B:a.indices 190362=levelHeapBase base n)
    (side:a.indices 114352=base ∨ a.indices 114352=base+3*n)
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (trees:HeapKeys (Nat.clog 2 (n+1)) (levelHeapBase base n) (paddedCellKeys x h) a.memory):
    ∃ f,execute closeSpatialLevel 7 a=some f ∧ Halted closeSpatialLevel f ∧ StoredSpatialLevel x h base f.memory ∧
      (∀ y,y≠levelHeapBase base n → f.memory y=a.memory y) ∧
      (∀ k,k≠114311 → k≠190459 → f.indices k=a.indices k) ∧ ∀ k,k≠190460 → f.registers k=a.registers k:=by
  obtain ⟨prep,hp,_⟩:=program_correct deriveBankBase a pc
  let b:={run deriveBankBase a with pc:=0}
  have left:b.indices 114311=base:=by simp [b,deriveBankBase,run,applyAssignment,value,destination,dim,B,levelHeapBase]
  have same(k:ℕ)(k0:k≠114311)(k1:k≠190459):b.indices k=a.indices k:=by
    simp [b,deriveBankBase,run,applyAssignment,value,destination,Function.update_apply,k0,k1]
  have dst:b.indices 190362=levelHeapBase base n:=(same _ (by decide) (by decide)).trans B
  have ptr:b.indices 114352=a.indices 114352:=same _ (by decide) (by decide)
  have bm:b.memory=a.memory:=run_memory _ _
  have br:b.registers=a.registers:=run_reals _ _
  obtain ⟨f,tag,hf,fi,facts,prefixPres,valid,fr⟩:=store_sort_bank_tag b rfl n (by rw [left,ptr];exact side)
  rw [dst,left,ptr] at facts
  have reg : levelSortedBase base n f.memory=a.indices 114352:=by
    rcases facts with ⟨zero,first⟩|⟨one,second⟩
    · simp [levelSortedBase,zero,first]
    · simp [levelSortedBase,one,second]
  have before(y:ℕ)(other:y≠levelHeapBase base n):f.memory y=a.memory y:=(prefixPres y (by rw [dst];exact other)).trans (congrFun bm y)
  have sh:a.indices 114352+3*n≤levelHeapBase base n:=by unfold levelHeapBase;omega
  have record:StoredSpatialLevel x h base f.memory:=by
    refine ⟨facts.imp And.left And.left,?_,?_⟩
    · rw [reg];exact sorted_rows_prefix x h _ _ rows sh (fun y lt=>before y (ne_of_lt lt))
    · have old:HeapKeys (Nat.clog 2 (n+1)) (b.indices 190362) (paddedCellKeys x h) b.memory:=by rw [dst,bm];exact trees
      have preserved:=valid _ _ old;rw [dst] at preserved;exact preserved
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ prep hp tag,halted_sequence _ _ _ hf,record,before,
    fun k k0 k1=>(congrFun fi k).trans (same k k0 k1),fun k no=>(fr k no).trans (congrFun br k)⟩
end NLARootBatch.MomentGeometry
end
