module

public import SpectralRegularisation.Implementation.RootSeedRowInterpolationWork

@[expose] public section

/-! Exact cyclic pole assignment by an explicit first-row correction.
Determinant linearity and the conventional adjugate are reused from Mathlib;
no nonsingularity of H or of a sampled characteristic matrix is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPoleAssignment
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedRowInterpolation NLARootSeedKrylov

theorem det_updateRow_linear {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (row : Fin n) (v : Fin n → R) :
    (Matrix.updateRow M row v).det=∑i,v i*Matrix.adjugate M i row := by
  have hh:=congrFun (Matrix.cramer_eq_adjugate_mulVec M.transpose v) row
  simpa only [Matrix.cramer_transpose_apply,← Matrix.adjugate_transpose,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using hh

theorem det_updateRow_sub_self {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (row : Fin n) (v : Fin n → R) :
    (Matrix.updateRow M row (M row-v)).det=M.det-∑i,v i*Matrix.adjugate M i row := by
  have hn : (Matrix.updateRow M row (-v)).det=-(Matrix.updateRow M row v).det := by
    simpa only [neg_one_smul,neg_one_mul] using Matrix.det_updateRow_smul M row (-1:R) v
  rw [sub_eq_add_neg,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,hn,det_updateRow_linear]
  ring

def assignedRowMatrix {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) : CMatrix n :=
  Matrix.updateRow H ⟨0,hpos⟩ (H ⟨0,hpos⟩+ell)

theorem charmatrix_assignedRowMatrix {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) :
    Matrix.charmatrix (assignedRowMatrix H hpos ell)=
      Matrix.updateRow (Matrix.charmatrix H) ⟨0,hpos⟩
        ((Matrix.charmatrix H) ⟨0,hpos⟩-(fun j => C (ell j))) := by
  classical
  ext i j : 1
  by_cases hi : i=(⟨0,hpos⟩ : Fin n)
  · subst i
    simp only [assignedRowMatrix,Matrix.charmatrix_apply,Matrix.updateRow_self,
      Pi.add_apply,Pi.sub_apply,Polynomial.C_add]
    ring
  · simp only [assignedRowMatrix,Matrix.charmatrix_apply,Matrix.updateRow_ne hi]

theorem assignedRowMatrix_charpoly {n : ℕ} (H : CMatrix n) (hpos : 0<n) (ell : Fin n → ℂ) :
    (assignedRowMatrix H hpos ell).charpoly=H.charpoly-rowPolynomial H hpos ell := by
  change (Matrix.charmatrix (assignedRowMatrix H hpos ell)).det=_
  rw [charmatrix_assignedRowMatrix,det_updateRow_sub_self]
  rfl

theorem assigned_correction_charpoly {n : ℕ} (H : CMatrix n) (hpos : 0<n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic) (hDegree : f.natDegree=n) :
    (assignedRowMatrix H hpos (correctionRow H f)).charpoly=f := by
  rw [assignedRowMatrix_charpoly,correctionRow_polynomial_eq H hpos hUnit f hf hDegree]
  ring

end NLARootSeedPoleAssignment
end
