module

public import SpectralRegularisation.Implementation.RootSeedAssignedEigenvectorsWork
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-! Distinct assigned nodes give an actual eigenbasis, reusing Mathlib's
linear independence of eigenvectors for distinct eigenvalues.
No basis or invertibility promise is added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAssignedEigenbasis
open DeterministicSpectralRegularisation Polynomial Matrix
open NLARootSeedKrylov NLARootSeedRowInterpolation NLARootSeedPoleAssignment
open NLARootSeedAdjugateEvaluation NLARootSeedAssignedEigenvectors

def eigenvectorMatrix {n : ℕ} (H : CMatrix n) (hpos : 0 < n) (nodes : Fin n→ℂ) : CMatrix n :=
  fun row col=>adjugateColumn H hpos (nodes col) row

theorem assigned_eigenvectors_linearIndependent {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n→ℂ) (hNodes : Function.Injective nodes)
    (hRoots : ∀i,f.eval (nodes i)=0) :
    LinearIndependent ℂ (fun i=>adjugateColumn H hpos (nodes i)) := by
  apply Module.End.eigenvectors_linearIndependent'
    (Matrix.mulVecLin (assignedRowMatrix H hpos (correctionRow H f))) nodes hNodes
  intro i
  have he:=assigned_correction_eigenvector H hpos hUnit f hf hDegree (nodes i) (hRoots i)
  exact ⟨Module.End.mem_eigenspace_iff.mpr he.1,he.2⟩

theorem eigenvectorMatrix_isUnit {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n→ℂ) (hNodes : Function.Injective nodes)
    (hRoots : ∀i,f.eval (nodes i)=0) :
    IsUnit (eigenvectorMatrix H hpos nodes) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply Matrix.mulVec_injective_iff.mpr
  exact assigned_eigenvectors_linearIndependent H hpos hUnit f hf hDegree nodes hNodes hRoots

theorem assigned_mul_eigenvectorMatrix {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n→ℂ) (hRoots : ∀i,f.eval (nodes i)=0) :
    assignedRowMatrix H hpos (correctionRow H f)*eigenvectorMatrix H hpos nodes=
      eigenvectorMatrix H hpos nodes*Matrix.diagonal nodes := by
  ext row col : 1
  have he:=congrFun
    (assigned_correction_eigenvector H hpos hUnit f hf hDegree (nodes col) (hRoots col)).1 row
  simpa [eigenvectorMatrix,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.mulVec,dotProduct,mul_comm] using he

theorem assigned_exact_diagonalization {n : ℕ} (H : CMatrix n) (hpos : 0 < n)
    (hUnit : IsUnit (krylovMatrix H)) (f : ℂ[X]) (hf : f.Monic)
    (hDegree : f.natDegree=n) (nodes : Fin n→ℂ) (hNodes : Function.Injective nodes)
    (hRoots : ∀i,f.eval (nodes i)=0) :
    let X:=eigenvectorMatrix H hpos nodes
    X*X⁻¹=1 ∧ X⁻¹*X=1 ∧
      assignedRowMatrix H hpos (correctionRow H f)=X*Matrix.diagonal nodes*X⁻¹ := by
  dsimp only
  have hx:=eigenvectorMatrix_isUnit H hpos hUnit f hf hDegree nodes hNodes hRoots
  have hd:=(Matrix.isUnit_iff_isUnit_det _).mp hx
  refine ⟨Matrix.mul_nonsing_inv _ hd,Matrix.nonsing_inv_mul _ hd,?_⟩
  calc
    _ = assignedRowMatrix H hpos (correctionRow H f)*
        (eigenvectorMatrix H hpos nodes*(eigenvectorMatrix H hpos nodes)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hd,mul_one]
    _ = (assignedRowMatrix H hpos (correctionRow H f)*eigenvectorMatrix H hpos nodes)*
        (eigenvectorMatrix H hpos nodes)⁻¹ := (mul_assoc _ _ _).symm
    _ = _ := by rw [assigned_mul_eigenvectorMatrix H hpos hUnit f hf hDegree nodes hRoots]

end NLARootSeedAssignedEigenbasis
end
