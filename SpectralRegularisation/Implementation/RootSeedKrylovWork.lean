module

public import SpectralRegularisation
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! Cyclicity of a proper upper Hessenberg matrix from its actual Krylov
vectors. Matrix-power composition and the triangular determinant formula
reuse the pinned Mathlib proofs. No characteristic-polynomial, inverse,
basis, trace or execution oracle is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylov
open DeterministicSpectralRegularisation Matrix
open scoped Matrix.Norms.L2Operator

def firstCoordinate (n : ℕ) (i : Fin n) : ℂ := if i.val=0 then 1 else 0

def upperHessenberg {n : ℕ} (H : CMatrix n) : Prop :=
  ∀row col : Fin n, col.val+1<row.val → H row col=0

def krylovVector {n : ℕ} (H : CMatrix n) : ℕ → Fin n → ℂ
  | 0 => firstCoordinate n
  | k+1 => H.mulVec (krylovVector H k)

def krylovMatrix {n : ℕ} (H : CMatrix n) : CMatrix n :=
  fun row col => krylovVector H col.val row

theorem krylovVector_eq_pow_mulVec {n : ℕ} (H : CMatrix n) (k : ℕ) :
    krylovVector H k=(H^k).mulVec (firstCoordinate n) := by
  induction k with
  | zero => simp [krylovVector]
  | succ k ih =>
    simp only [krylovVector,ih,pow_succ',Matrix.mulVec_mulVec]

theorem krylov_support {n : ℕ} (H : CMatrix n) (hH : upperHessenberg H)
    (k : ℕ) (row : Fin n) (hrow : k<row.val) :
    krylovVector H k row=0 := by
  induction k generalizing row with
  | zero =>
    simp [krylovVector,firstCoordinate,show row.val≠0 by omega]
  | succ k ih =>
    change (∑col : Fin n, H row col*krylovVector H k col)=0
    apply Finset.sum_eq_zero
    intro col _
    by_cases hc : col.val≤k
    · rw [hH row col (by omega),zero_mul]
    · rw [ih col (by omega),mul_zero]

theorem krylov_next_diagonal {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (i j : Fin n) (hij : i.val=j.val+1) :
    krylovVector H (j.val+1) i=H i j*krylovVector H j.val j := by
  change (∑col : Fin n, H i col*krylovVector H j.val col)=_
  apply Finset.sum_eq_single j
  · intro col _ hne
    by_cases hc : col.val<j.val
    · rw [hH i col (by omega),zero_mul]
    · have hval : col.val≠j.val := by
        intro hh
        exact hne (Fin.ext hh)
      rw [krylov_support H hH j.val col (by omega),mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

theorem krylov_diagonal_ne_zero {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → H i j≠0) (i : Fin n) :
    krylovVector H i.val i≠0 := by
  have aux : ∀k : ℕ, ∀hk : k<n, krylovVector H k ⟨k,hk⟩≠0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [krylovVector,firstCoordinate]
    | succ k ih =>
      intro hk
      have hkn : k<n := by omega
      rw [krylov_next_diagonal H hH ⟨k+1,hk⟩ ⟨k,hkn⟩ rfl]
      exact mul_ne_zero (hSub _ _ rfl) (ih hkn)
  exact aux i.val i.isLt

theorem krylovMatrix_isUpperTriangular {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) : (krylovMatrix H).IsUpperTriangular := by
  intro i j hij
  exact krylov_support H hH j.val i hij

theorem krylovMatrix_det {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) :
    (krylovMatrix H).det=∏i : Fin n, krylovVector H i.val i := by
  exact Matrix.det_of_isUpperTriangular (krylovMatrix_isUpperTriangular H hH)

theorem krylovMatrix_det_ne_zero {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → H i j≠0) :
    (krylovMatrix H).det≠0 := by
  rw [krylovMatrix_det H hH]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => krylov_diagonal_ne_zero H hH hSub i)

theorem krylovMatrix_isUnit {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → H i j≠0) :
    IsUnit (krylovMatrix H) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (krylovMatrix_det_ne_zero H hH hSub)

end NLARootSeedKrylov
end
