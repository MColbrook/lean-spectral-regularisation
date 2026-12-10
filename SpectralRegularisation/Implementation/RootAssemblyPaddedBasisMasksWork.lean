module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedBasisAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix

variable {m d n : ℕ} {R : Type*} [Ring R]

/-- Mask the first square block of a full parent matrix. -/
def leading (q : Fin m ⊕ Fin d ≃ Fin n) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R :=
  match q.symm i,q.symm j with
  | .inl _,.inl _ => M i j
  | _,_ => 0

/-- Write a child matrix into the last square block. -/
def trailing (q : Fin m ⊕ Fin d ≃ Fin n) (U : Matrix (Fin d) (Fin d) R) (i j : Fin n) : R :=
  match q.symm i,q.symm j with
  | .inr a,.inr b => U a b
  | _,_ => 0

theorem leading_of_gathered (q : Fin m ⊕ Fin d ≃ Fin n) (e : Fin m ↪ Fin n)
    (Y G : Matrix (Fin n) (Fin n) R) (h : ∀ i j,G i (q (.inl j))=Y i (e j)) :
    Matrix.submatrix (leading q G) q q = retained (d:=d) (fun a j => Y (q (.inl a)) (e j)) := by
  ext (i | i) (j | j) <;> simp [Matrix.submatrix,leading,retained,fromBlocks,h]

/-- The selected columns of the ordinary transpose are the dual rows.
The transpose back into parent coordinates inserts precisely W. -/
theorem leading_of_dual_gather (q : Fin m ⊕ Fin d ≃ Fin n) (e : Fin m ↪ Fin n)
    (Z G : Matrix (Fin n) (Fin n) R) (h : ∀ i j,G i (q (.inl j))=Z (e j) i) :
    Matrix.submatrix (leading q G.transpose) q q = retained (d:=d) (fun j a => Z (e j) (q (.inl a))) := by
  ext (i | i) (j | j) <;> simp [Matrix.submatrix,leading,retained,fromBlocks,h,Matrix.transpose_apply]

theorem trailing_of_child (q : Fin m ⊕ Fin d ≃ Fin n) (U : Matrix (Fin d) (Fin d) R) :
    Matrix.submatrix (trailing q U) q q=exceptional (m:=m) U := by
  ext (i | i) (j | j) <;> simp [Matrix.submatrix,trailing,exceptional,fromBlocks]

end NLARootAssemblyPaddedBasis
end
