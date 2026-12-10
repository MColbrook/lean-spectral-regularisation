module

public import SpectralRegularisation.Implementation.StructuredInversePaddingAlgebraWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingDisplacement
open Matrix DeterministicSpectralRegularisation NLAFixedRankMatrixRecursion
  NLAIdentityPaddingRefinement NLAStructuredInversePaddingAlgebra

theorem diagonal_sumNodes (n extra : ℕ) (nodes : Fin n → ℂ) :
    diagonal (sumNodes n extra nodes)=fromBlocks (diagonal nodes) 0 0
      (diagonal (fun i : Fin extra => ((17+n+i.val:ℕ):ℂ))) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [sumNodes,diagonal_apply]

theorem block_displacement (n extra w : ℕ) (A : CMatrix n)
    (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ) (nodes : Fin n → ℂ)
    (h : diagonal nodes*A-A*diagonal nodes=U*V) :
    diagonal (sumNodes n extra nodes)*fromBlocks A 0 0 (1 : CMatrix extra)-
      fromBlocks A 0 0 (1 : CMatrix extra)*diagonal (sumNodes n extra nodes)=
      fromRows U (0 : Matrix (Fin extra) (Fin w) ℂ)*fromCols V 0 := by
  rw [diagonal_sumNodes,fromBlocks_multiply,fromBlocks_multiply,fromRows_mul_fromCols]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_one,Matrix.one_mul]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change (diagonal nodes*A-A*diagonal nodes) i j=(U*V) i j
    exact congrFun (congrFun h i) j
  all_goals simp

theorem transport_displacement {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : ℕ) (e : J ≃ I) (D : I → ℂ) (A : Matrix I I ℂ)
    (U : Matrix I (Fin w) ℂ) (V : Matrix (Fin w) I ℂ)
    (h : diagonal D*A-A*diagonal D=U*V) :
    diagonal (D ∘ e)*A.submatrix e e-A.submatrix e e*diagonal (D ∘ e)=
      U.submatrix e id*V.submatrix id e := by
  rw [←submatrix_diagonal_equiv D e,
    submatrix_mul_equiv (diagonal D) A e e e,
    submatrix_mul_equiv A (diagonal D) e e e]
  change (diagonal D*A-A*diagonal D).submatrix e e=_
  rw [h]
  exact (submatrix_mul_equiv U V e (Equiv.refl (Fin w)) e).symm

def paddedU (n N w : ℕ) (hN : n ≤ N) (U : Matrix (Fin n) (Fin w) ℂ) : Matrix (Fin N) (Fin w) ℂ :=
  (fromRows U (0 : Matrix (Fin (N-n)) (Fin w) ℂ)).submatrix (paddingEquiv n N hN).symm id

def paddedV (n N w : ℕ) (hN : n ≤ N) (V : Matrix (Fin w) (Fin n) ℂ) : Matrix (Fin w) (Fin N) ℂ :=
  (fromCols V (0 : Matrix (Fin w) (Fin (N-n)) ℂ)).submatrix id (paddingEquiv n N hN).symm

/-- Identity padding and zero extension preserve the SAME displacement width.
The new diagonal node list is explicitly defined, rather than supplied. -/
theorem padded_displacement (n N w : ℕ) (hN : n ≤ N) (A : CMatrix n)
    (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ) (nodes : Fin n → ℂ)
    (h : diagonal nodes*A-A*diagonal nodes=U*V) :
    diagonal (extendedNodes n N hN nodes)*paddedIdentity n N hN A-
      paddedIdentity n N hN A*diagonal (extendedNodes n N hN nodes)=
        paddedU n N w hN U*paddedV n N w hN V := by
  exact transport_displacement w (paddingEquiv n N hN).symm (sumNodes n (N-n) nodes)
    (fromBlocks A 0 0 (1 : CMatrix (N-n))) (fromRows U 0) (fromCols V 0)
    (block_displacement n (N-n) w A U V nodes h)

end NLAStructuredInversePaddingDisplacement

