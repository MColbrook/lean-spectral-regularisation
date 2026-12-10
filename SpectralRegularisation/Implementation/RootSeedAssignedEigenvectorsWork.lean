module

public import SpectralRegularisation.Implementation.RootSeedAdjugateEvaluationWork
public import SpectralRegularisation.Implementation.RootSeedPoleAssignmentWork

@[expose] public section

/-! The evaluated conventional adjugate column is an exact, nonzero
eigenvector after the explicit row correction. Matrix.mul_adjugate and
polynomial evaluation are reused from pinned Mathlib. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAssignedEigenvectors
open DeterministicSpectralRegularisation Polynomial Matrix Finset
open NLARootSeedKrylov NLARootSeedRowInterpolation NLARootSeedPoleAssignment
open NLARootSeedAdjugateEvaluation

theorem adjugateColumn_equation {n : ℕ} (H : CMatrix n) (hpos : 0 < n) (z : ℂ) :
    z • adjugateColumn H hpos z-H.mulVec (adjugateColumn H hpos z)=
      H.charpoly.eval z • firstCoordinate n := by
  funext row
  have he:=congrArg (fun p : ℂ[X]=>p.eval z)
    (congrFun (congrFun (Matrix.mul_adjugate (Matrix.charmatrix H)) row) ⟨0,hpos⟩)
  by_cases hr : row=(⟨0,hpos⟩ : Fin n)
  · subst row
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,apply_ite,Polynomial.eval_finsetSum,Polynomial.eval_mul,Matrix.charmatrix_apply,adjugateColumn,firstCoordinate,Matrix.charpoly,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul] using he
  · have hv : row.val≠0 := by
      intro hh
      exact hr (Fin.ext hh)
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,apply_ite,Polynomial.eval_finsetSum,Polynomial.eval_mul,Matrix.charmatrix_apply,adjugateColumn,firstCoordinate,Matrix.charpoly,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul,hr,hv] using he

theorem assignedRowMatrix_mulVec {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (ell v : Fin n→ℂ) :
    (assignedRowMatrix H hpos ell).mulVec v=
      H.mulVec v+(ell ⬝ᵥ v) • firstCoordinate n := by
  funext row
  by_cases hr : row=(⟨0,hpos⟩ : Fin n)
  · subst row
    simp [assignedRowMatrix,Matrix.mulVec,dotProduct,firstCoordinate,
      add_mul,Finset.sum_add_distrib]
  · have hv : row.val≠0 := by
      intro hh
      exact hr (Fin.ext hh)
    simp [assignedRowMatrix,Matrix.updateRow_ne hr,Matrix.mulVec,
      dotProduct,firstCoordinate,hv]

theorem correction_dot_adjugateColumn {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (z : ℂ) :
    correctionRow H f ⬝ᵥ adjugateColumn H hpos z=
      H.charpoly.eval z-f.eval z := by
  have he:=congrArg (fun p : ℂ[X]=>p.eval z)
    (correctionRow_polynomial_eq H hpos hUnit f hf hDegree)
  simpa [rowPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_sub,adjugateColumn,dotProduct] using he

theorem assigned_correction_eigenvector {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (z : ℂ) (hz : f.eval z=0) :
    (assignedRowMatrix H hpos (correctionRow H f)).mulVec
        (adjugateColumn H hpos z)=z • adjugateColumn H hpos z ∧
      adjugateColumn H hpos z≠0 := by
  constructor
  · rw [assignedRowMatrix_mulVec,
      correction_dot_adjugateColumn H hpos hUnit f hf hDegree z,hz,sub_zero]
    have he:=adjugateColumn_equation H hpos z
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp he).symm
  · exact adjugateColumn_ne_zero H hpos hUnit z

end NLARootSeedAssignedEigenvectors
end
