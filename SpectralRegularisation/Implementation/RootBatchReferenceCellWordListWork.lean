module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceCardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
def StoredOrdinals {n:ℕ} (xs:List (Fin n)) (base:ℕ) (mem:ℕ→ℝ):Prop:=
  ∀ j (ok:j<xs.length),mem (base+j)=(xs[j].val:ℝ)
theorem StoredOrdinals.transport {n base:ℕ} {xs:List (Fin n)} {a b:ℕ→ℝ} (s:StoredOrdinals xs base a)
    (equal:∀ k,base≤k → k<base+xs.length → b k=a k):StoredOrdinals xs base b:=by
  intro j ok;rw [equal (base+j) (by omega) (by omega)];exact s j ok

theorem StoredOrdinals.join {n base:ℕ} {xs ys:List (Fin n)} {mem:ℕ→ℝ} (left:StoredOrdinals xs base mem)
    (right:StoredOrdinals ys (base+xs.length) mem):StoredOrdinals (xs++ys) base mem:=by
  intro j ok;by_cases lo:j<xs.length
  · rw [List.getElem_append_left lo];exact left j lo
  · have r:j-xs.length<ys.length:=by simp only [List.length_append] at ok;omega
    rw [List.getElem_append_right (by omega : xs.length≤j)]
    have pos:base+j=base+xs.length+(j-xs.length):=by omega
    rw [pos];exact right _ r

theorem CellSlice.word_list {n:ℕ} {x:Fin n→ℂ} {h l u B:ℕ} {I:GridKey} {mem:ℕ→ℝ}
    (s:CellSlice x h I l u B mem):
    ∃ xs:List (Fin n),xs.length=u-l ∧ xs.Nodup ∧
      (∀ i:Fin n,i∈xs ↔ sourceKey (cellWidth h) (x i)=I) ∧ StoredOrdinals xs B mem:=by
  classical
  let e:=s.members
  let xs:=List.ofFn (fun j:Fin (u-l)=>(e j).val)
  have len:xs.length=u-l:=by simp [xs]
  refine ⟨xs,len,?_,?_,?_⟩
  · apply List.nodup_ofFn.mpr
    intro i j eq;exact e.injective (Subtype.ext eq)
  · intro i;change i∈List.ofFn _ ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j,he⟩;rw [←he];exact (e j).property
    · intro hi
      let old:{i:Fin n // sourceKey (cellWidth h) (x i)=I}:=⟨i,hi⟩
      exact ⟨e.symm old,congrArg Subtype.val (e.apply_symm_apply old)⟩
  · intro j hi
    let q:Fin (u-l):=⟨j,by omega⟩
    simpa [xs,e,q] using s.physical_unique q
end NLARootBatch.MomentGeometry
end
