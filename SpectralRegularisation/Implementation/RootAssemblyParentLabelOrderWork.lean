module


public import SpectralRegularisation.Implementation.RootAssemblyGridCompactLoopWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyGridOrigin

/-- Two strictly increasing enumerations of the same selected labels agree
entry by entry, including when there are no selected labels. -/
theorem equal_labels {m n:ℕ} (e f:Fin m ↪ Fin n) (em:StrictMono e) (fm:StrictMono f)
    (ranges:∀ k:Fin n,(∃ i,e i=k) ↔ (∃ i,f i=k)) : e=f:=by
  apply Function.Embedding.ext
  intro i
  have all (r:ℕ) (k:Fin m) (val:k.val=r):e k=f k:=by
    induction r using Nat.strong_induction_on generalizing k with
    | h r ih =>
      apply le_antisymm
      · by_contra! less
        obtain ⟨j,hj⟩:=(ranges (f k)).mpr ⟨k,rfl⟩
        have small:j<k:=em.lt_iff_lt.mp (hj ▸ less)
        have eq:=ih j.val (val ▸ small) j rfl
        exact (ne_of_lt small) (f.injective (eq.symm.trans hj))
      · by_contra! less
        obtain ⟨j,hj⟩:=(ranges (e k)).mp ⟨k,rfl⟩
        have small:j<k:=fm.lt_iff_lt.mp (hj ▸ less)
        have eq:=ih j.val (val ▸ small) j rfl
        exact (ne_of_lt small) (e.injective (eq.trans hj))
  exact all i.val i rfl

end NLARootAssemblyGridOrigin

end
