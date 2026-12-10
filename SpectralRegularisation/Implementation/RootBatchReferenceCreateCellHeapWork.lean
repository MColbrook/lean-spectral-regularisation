module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapBuilderWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLeafBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def setInternalCount:List Assignment:=[.literal 190376 1,.sub 180012 190365 190376]
def createCellHeap:=sequenceProgram (countedGroups writeHeapLeaf)
  (sequenceProgram (program setInternalCount) (countedGroups copyHeapLink))
def cellHeapChanges:List ℕ:=[180012,181220,183048,190370,190371,190373,190374,190376]
theorem create_cell_heap (a:MachineState) (pc:a.pc=0) (H n:ℕ)
    (dim:a.indices 114310=n) (width:a.indices 190365=2^H) (count:a.indices 180012=2^H)
    (room:a.indices 114352+3*n≤a.indices 190362):
    let P:=2^H
    let B:=a.indices 190362
    let keys:=physicalLeafValue n (a.indices 114352) (a.registers 190368) a.memory
    ∃ t f,execute createCellHeap t a=some f ∧ Halted createCellHeap f ∧ t≤24*P+12 ∧
      HeapKeys H B keys f.memory ∧
      (∀ z,z<B ∨ B+2*P≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉cellHeapChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉[190371,190374,190375] → f.registers k=a.registers k:=by
  intro P B keys
  obtain ⟨u,s,first,hs,tu,leaf,away,ix,rx⟩:=fill_heap_leaves a pc P n count width dim (by omega)
  let b:={s with pc:=0}
  obtain ⟨mid,hm,_⟩:=program_correct setInternalCount b rfl
  let c:={run setInternalCount b with pc:=0}
  have w:b.indices 190365=P:=(ix _ (by decide)).trans width
  have cap:c.indices 180012=P-1:=by simp [c,setInternalCount,run,applyAssignment,value,destination,w]
  have core(k:ℕ)(k1:k≠180012)(k2:k≠190376):c.indices k=s.indices k:=by
    simp [c,b,setInternalCount,run,applyAssignment,value,destination,Function.update_apply,k1,k2]
  have dest:c.indices 190362=B:=(core _ (by decide) (by decide)).trans (ix _ (by decide))
  have size:c.indices 190365=P:=(core _ (by decide) (by decide)).trans w
  have cm:c.memory=s.memory:=run_memory _ _
  have leaves:∀ j:ℕ,j<P → c.memory (c.indices 190362+(P+j))=keys j:=by
    intro j small;rw [cm,dest];exact (by simpa [B,Nat.add_assoc] using leaf j small)
  obtain ⟨v,g,body,hg,tv,tab,frame,ic,rc⟩:=build_heap_links c rfl H keys size cap leaves
  rw [dest] at tab frame
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hs (execute_sequence _ _ _ _ _ _ _ mid hm body),
    halted_sequence _ _ _ (halted_sequence _ _ _ hg),?_,tab,?_,?_,?_⟩
  · change u+1+(2+1+v)≤24*P+12
    change v≤10*(P-1)+4 at tv
    omega
  · intro z out;change g.memory z=_;rw [frame _ (by change z<B+1 ∨ B+P≤z;omega),cm]
    exact away _ (by dsimp [B] at out;omega)
  · intro k notin;change g.indices k=_
    have h1:k∉heapBuilderChanges:=by simpa [heapBuilderChanges,cellHeapChanges] using (show k∉heapBuilderChanges by
      intro h;apply notin;simp [heapBuilderChanges] at h;simp [cellHeapChanges];tauto)
    have h2:k∉leafIdxChanges:=by intro h;apply notin;simp [leafIdxChanges] at h;simp [cellHeapChanges];tauto
    have o1:k≠180012:=by intro eq;subst k;exact notin (by decide)
    have o2:k≠190376:=by intro eq;subst k;exact notin (by decide)
    exact (ic _ h1).trans ((core _ o1 o2).trans (ix _ h2))
  · intro k good;change g.registers k=_
    simp at good
    exact (rc k (by tauto)).trans ((congrFun (run_reals setInternalCount b) k).trans (rx k (by tauto) (by tauto)))
end NLARootBatch.MomentGeometry
end
