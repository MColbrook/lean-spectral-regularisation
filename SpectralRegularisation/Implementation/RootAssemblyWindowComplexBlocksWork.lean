module


public import SpectralRegularisation.Implementation.RootAssemblyWindowMasksWork
public import Mathlib.Data.Complex.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis

/-- Two consecutive real words represent one complex scalar. -/
def entry (w:ℕ→ℝ) (base stride row col:ℕ):ℂ:=
  ⟨w (base+2*(row*stride+col)),w (base+2*(row*stride+col)+1)⟩

theorem leading_from_words {n m d source dest:ℕ} (a z:ℕ→ℝ)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val)
    (words:∀ i j:Fin n,∀ b,b<2 → z (dest+2*(i.val*n+j.val)+b)=
      if 0≤i.val ∧ i.val<0+m ∧ 0≤j.val ∧ j.val<0+m then
        a (source+2*((i.val-0)*n+(j.val-0))+b) else 0):
    (fun i j:Fin n=>entry z dest n i.val j.val)=leading q (fun i j:Fin n=>entry a source n i.val j.val):=by
  apply leading_window q low high
  intro i j
  have re:=words i j 0 (by decide)
  have im:=words i j 1 (by decide)
  by_cases inside:i.val<m ∧ j.val<m
  · rw [if_pos inside]
    apply Complex.ext
    · simpa [entry,inside] using re
    · simpa [entry,inside] using im
  · rw [if_neg inside]
    apply Complex.ext
    · simpa [entry,inside] using re
    · simpa [entry,inside] using im

theorem trailing_from_words {n m d source dest:ℕ} (a z:ℕ→ℝ)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val) (size:m+d=n)
    (words:∀ i j:Fin n,∀ b,b<2 → z (dest+2*(i.val*n+j.val)+b)=
      if m≤i.val ∧ i.val<m+d ∧ m≤j.val ∧ j.val<m+d then
        a (source+2*((i.val-m)*d+(j.val-m))+b) else 0):
    (fun i j:Fin n=>entry z dest n i.val j.val)=trailing q (fun i j:Fin d=>entry a source d i.val j.val):=by
  apply trailing_window q low high size
  intro i j
  have bounds:i.val<m+d ∧ j.val<m+d:=by rw [size];exact ⟨i.isLt,j.isLt⟩
  have re:=words i j 0 (by decide)
  have im:=words i j 1 (by decide)
  by_cases inside:m≤i.val ∧ m≤j.val
  · rw [dif_pos inside]
    apply Complex.ext
    · simpa [entry,bounds.1,bounds.2,inside.1,inside.2] using re
    · simpa [entry,bounds.1,bounds.2,inside.1,inside.2] using im
  · rw [dif_neg inside]
    apply Complex.ext
    · simpa [entry,bounds.1,bounds.2,inside] using re
    · simpa [entry,bounds.1,bounds.2,inside] using im

end NLARootAssemblyPaddedBasis
end
