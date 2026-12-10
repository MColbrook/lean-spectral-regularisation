module

public import SpectralRegularisation

@[expose] public section

/-! Row swaps and row subtraction in finite matrices. The determinant identities used in the
proofs are from the pinned Mathlib dependency. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open Matrix
open scoped BigOperators

def swapRows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  A.submatrix (Equiv.swap i j) id

def subtractRow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) (c : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  A.updateRow i (A i-c • A j)

def PartialUpper {k : ℕ} (j : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ i col : Fin k,col.val < j → col.val < i.val → A i col=0

theorem swapRows_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) (hij : i ≠ j) :
    (swapRows A i j).det=-A.det := by
  unfold swapRows
  rw [Matrix.det_permute,Equiv.Perm.sign_swap hij]
  simp

theorem subtractRow_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) (hij : i ≠ j) (c : ℂ) :
    (subtractRow A i j c).det=A.det := by
  simpa only [subtractRow,sub_eq_add_neg,neg_smul] using
    Matrix.det_updateRow_add_smul_self A hij (-c)

theorem subtractRow_pivot_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) (hPivot : A j j ≠ 0) :
    subtractRow A i j (A i j/A j j) i j=0 := by
  simp only [subtractRow,Matrix.updateRow_self,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [div_mul_cancel₀ _ hPivot,sub_self]

theorem singular_column_det_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (j : ℕ) (hj : j < k) (hUpper : PartialUpper j A)
    (hColumn : ∀ i : Fin k,j ≤ i.val → A i ⟨j,hj⟩=0) : A.det=0 := by
  classical
  let p : Fin k→Prop:=fun i=>i.val < j
  have hBlock:=Matrix.twoBlockTriangular_det A p (by
    intro i hi col hc
    exact hUpper i col hc (by dsimp only [p] at hi hc;omega))
  let pivot : {i : Fin k // ¬p i}:=⟨⟨j,hj⟩,by dsimp only [p];omega⟩
  have hZero : (Matrix.toSquareBlockProp A (fun i=>¬p i)).det=0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero pivot
    intro i
    change A i.val ⟨j,hj⟩=0
    exact hColumn i.val (by have h:=i.property;dsimp only [p] at h;omega)
  rw [hBlock,hZero,mul_zero]

theorem completed_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hUpper : PartialUpper k A) : A.det=∏i:Fin k,A i i := by
  apply Matrix.det_of_isUpperTriangular
  intro i j hji
  exact hUpper i j j.isLt hji

end NLAExactPivotDeterminantDraft
