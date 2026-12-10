module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedArrayDivisorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix
variable {R : Type*} [Field R]

def dividedMatrix {I:Type*} [DecidableEq I] (s:I→R) (N:Matrix I I R):Matrix I I R:=
  fun i j=>N i j/squareDivisor s i j

theorem reindex_divided {I J:Type*} [DecidableEq I] [DecidableEq J] (q:I ≃ J) (s:J→R) (N:Matrix J J R):
    (dividedMatrix s N).submatrix q q=dividedMatrix (s ∘ q) (N.submatrix q q):=by
  ext i j
  simp [dividedMatrix,Matrix.submatrix,squareDivisor]

/-- The arithmetic on ordinary finite row-major matrices, when placed
in the retained/child coordinates, is precisely the two block basis
formulas used by the paper. -/
theorem parent_products_reindexed {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n)
    (S J T RX RW EU EV:Matrix (Fin n) (Fin n) R) (s:Fin n→R)
    (X W:Matrix (Fin m) (Fin m) R) (U V:Matrix (Fin d) (Fin d) R)
    (v:Fin m→R) (w:Fin d→R)
    (rx:RX.submatrix q q=retained X) (rw':RW.submatrix q q=retained W)
    (eu:EU.submatrix q q=exceptional U) (ev:EV.submatrix q q=exceptional V)
    (spec:s ∘ q=Sum.elim v w):
    let H:=dividedMatrix s (RW*T*EU)
    let T':=T.submatrix q q
    let D:Matrix (Fin m) (Fin d) R:=fun i j=>(W*T'.toBlocks₁₂*U) i j/(w j-v i)
    (S*(RX+EU+RX*H)).submatrix q q=S.submatrix q q*fromBlocks X (X*D) 0 U ∧
      ((RW+EV-H*EV)*J).submatrix q q=fromBlocks W (-(D*V)) 0 V*J.submatrix q q:=by
  intro H T' D
  have mul (A B:Matrix (Fin n) (Fin n) R):(A*B).submatrix q q=A.submatrix q q*B.submatrix q q:=
    (Matrix.submatrix_mul_equiv A B q q q).symm
  have add (A B:Matrix (Fin n) (Fin n) R):(A+B).submatrix q q=A.submatrix q q+B.submatrix q q:=rfl
  have sub (A B:Matrix (Fin n) (Fin n) R):(A-B).submatrix q q=A.submatrix q q-B.submatrix q q:=rfl
  have h:H.submatrix q q=coupling D:=by
    change (dividedMatrix s (RW*T*EU)).submatrix q q=_
    rw [reindex_divided,spec,mul,mul,rw',eu,coupling_product]
    change (fun i j=>coupling (W*T'.toBlocks₁₂*U) i j / squareDivisor (Sum.elim v w) i j)=_
    rw [square_divide_coupling]
    ext (i | i) (j | j) <;> rfl
  constructor
  · rw [mul,add,add,mul,rx,eu,h,assembled_right]
  · rw [mul,sub,add,mul,rw',ev,h,assembled_left]

end NLARootAssemblyPaddedBasis
end
