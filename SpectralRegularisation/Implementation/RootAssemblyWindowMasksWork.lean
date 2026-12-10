module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedBasisMasksWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix

variable {m d n : ℕ} {R : Type*} [Ring R]

/-- Word coordinates for the leading copied square give the retained block
in the parent coordinates used for the conjugation. -/
theorem leading_window (q : Fin m ⊕ Fin d ≃ Fin n)
    (low : ∀ a : Fin m,(q (.inl a)).val=a.val)
    (high : ∀ b : Fin d,(q (.inr b)).val=m+b.val)
    (M G : Matrix (Fin n) (Fin n) R)
    (written : ∀ i j,G i j=if i.val<m ∧ j.val<m then M i j else 0) :
    G=leading q M := by
  ext i j
  obtain ⟨i,rfl⟩:=q.surjective i
  obtain ⟨j,rfl⟩:=q.surjective j
  cases i with
  | inl a =>
    cases j with
    | inl b => simp [written,low,leading,a.isLt,b.isLt]
    | inr b => simp [written,low,high,leading]
  | inr a =>
    cases j <;> simp [written,low,high,leading]

/-- Word coordinates for a trailing copied square give the child matrix.
Its first row and column both start at the actual retained dimension. -/
theorem trailing_window (q : Fin m ⊕ Fin d ≃ Fin n)
    (low : ∀ a : Fin m,(q (.inl a)).val=a.val)
    (high : ∀ b : Fin d,(q (.inr b)).val=m+b.val)
    (size : m+d=n) (U : Matrix (Fin d) (Fin d) R) (G : Matrix (Fin n) (Fin n) R)
    (written : ∀ i j,G i j=if h:m≤i.val ∧ m≤j.val then
      U ⟨i.val-m,by have := i.isLt;omega⟩ ⟨j.val-m,by have := j.isLt;omega⟩ else 0) :
    G=trailing q U := by
  ext i j
  obtain ⟨i,rfl⟩:=q.surjective i
  obtain ⟨j,rfl⟩:=q.surjective j
  cases i with
  | inl a =>
    have ha:=a.isLt
    cases j <;> simp [written,low,high,trailing,Nat.not_le.mpr ha]
  | inr a =>
    cases j with
    | inl b => simp [written,low,high,trailing,Nat.not_le.mpr b.isLt]
    | inr b => simp [written,low,high,trailing]

end NLARootAssemblyPaddedBasis
end
