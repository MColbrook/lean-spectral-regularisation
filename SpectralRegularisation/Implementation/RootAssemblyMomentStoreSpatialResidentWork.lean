module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSavedSpatialCellWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed

theorem store_resident_gram (side:Bool)(a:MachineState)(pc:a.pc=0){N b rows cols floor:ℕ}{M:Bool→ℕ→ℕ→ℝ}
    (ready:ResidentR a N b rows cols M)(room:recordOf side a+12≤floor)
    (rlist:a.indices 190480+rows≤a.indices 31)(clist:a.indices 190482+cols≤a.indices 31)
    (dataAddr:∀p,floor≤a.indices (nextColumn p) ∧ floor≤a.indices (nextBias p)):
    ∃ f,execute (storeGramRecord side) 78 a=some f ∧ Halted (storeGramRecord side) f ∧
      SavedGramCell (recordOf side a) floor (f.indices 31) N b rows cols (a.indices 190480) (a.indices 190482) (a.indices 191000)
        (fun p=>a.indices (nextColumn p)) (fun p=>a.indices (nextBias p)) M f.memory ∧
      (∀ x,x<recordOf side a ∨ recordOf side a+12≤x → f.memory x=a.memory x) ∧ f.indices 31=a.indices 31 ∧
      (∀ i,132700≤ i → i∉[133005,190527,190528,190529] → f.indices i=a.indices i) ∧
      (∀ i,132700≤ i → f.registers i=a.registers i):=by
  obtain ⟨f,ex,hh,fields,r8,old,ft,ix,re⟩:=store_gram_record side a pc
  have within(x:ℕ)(hx:floor≤x):f.memory x=a.memory x:=old x (Or.inr (room.trans hx))
  refine ⟨f,ex,hh,⟨room,ft ▸ rlist,ft ▸ clist,fun p=>(dataAddr p).1,fun p=>(dataAddr p).2,
    fun p=>ft ▸ ready.cs p,fun p=>ft ▸ ready.bs p,?_,r8.trans ready.place,ready.positive,ready.small,
    ready.budget,ready.bounds,?_⟩,old,ft,ix,re⟩
  · intro x hx
    have here:x∈gramRecordFields:=List.mem_append_left _ hx
    apply (fields _ here).trans
    simp only [liveCellFields,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [gramRecordValue,savedGramNumber,nextColumn,nextBias,ready.count,ready.height]
  · intro p;constructor
    · intro j hj
      exact (within _ (by have:=(dataAddr p).1;omega)).trans ((ready.data p).columns j hj)
    · intro i hi
      exact (within _ (by have:=(dataAddr p).2;omega)).trans ((ready.data p).biases i hi)
end NLARootBatch.MomentConstruction
end
