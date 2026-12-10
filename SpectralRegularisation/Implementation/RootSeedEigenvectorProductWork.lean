module

public import SpectralRegularisation.Implementation.RootSeedAssignedEigenbasisWork

@[expose] public section

/-! Reuse the checked adjugate-column and rank-one eigenvector identities
for the actual coefficient-matrix times descending-power matrix product.
The roots below are proved from the target product, rather than assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedEigenvectorProduct
open Polynomial Matrix DeterministicSpectralRegularisation
  NLARootSeedCoefficientMatrix NLARootSeedAdjugateEvaluation
  NLARootSeedAssignedEigenbasis NLARootSeedAssignedEigenvectors
  NLARootSeedKrylov NLARootSeedPoleAssignment NLARootSeedRowInterpolation
open scoped BigOperators

theorem coefficient_mul_descending {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (nodes : Fin n → ℂ) (V : CMatrix n)
    (hV : ∀ i j,V i j=nodes j^(n-1-i.val)) :
    candidateCoefficientMatrix H*V=eigenvectorMatrix H hpos nodes := by
  ext row col : 1
  have h := congrFun (adjugateColumn_eq_coefficient_mulVec H hpos (nodes col)) row
  simpa only [eigenvectorMatrix,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    descendingPowers,hV] using h.symm

theorem target_product_root {n : ℕ} (nodes : Fin n → ℂ) (j : Fin n) :
    (∏ i : Fin n,(X-C (nodes i))).eval (nodes j)=0 := by
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp

theorem assigned_coefficient_product {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n → ℂ)
    (hTarget : f=∏ i : Fin n,(X-C (nodes i))) (V : CMatrix n)
    (hV : ∀ i j,V i j=nodes j^(n-1-i.val)) :
    assignedRowMatrix H hpos (correctionRow H f)*(candidateCoefficientMatrix H*V)=
      (candidateCoefficientMatrix H*V)*Matrix.diagonal nodes := by
  rw [coefficient_mul_descending H hpos nodes V hV]
  apply assigned_mul_eigenvectorMatrix H hpos hUnit f hf hDegree nodes
  intro j
  rw [hTarget]
  exact target_product_root nodes j

theorem assigned_coefficient_column {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n → ℂ)
    (hTarget : f=∏ i : Fin n,(X-C (nodes i))) (V : CMatrix n)
    (hV : ∀ i j,V i j=nodes j^(n-1-i.val)) (j : Fin n) :
    (assignedRowMatrix H hpos (correctionRow H f)).mulVec
        (fun row=>(candidateCoefficientMatrix H*V) row j)=
      nodes j • (fun row=>(candidateCoefficientMatrix H*V) row j) := by
  have hCol : (fun row=>(candidateCoefficientMatrix H*V) row j)=
      adjugateColumn H hpos (nodes j) := by
    funext row
    exact congrFun (congrFun (coefficient_mul_descending H hpos nodes V hV) row) j
  rw [hCol]
  exact (assigned_correction_eigenvector H hpos hUnit f hf hDegree (nodes j)
    (by rw [hTarget]; exact target_product_root nodes j)).1

end NLARootSeedEigenvectorProduct
end
