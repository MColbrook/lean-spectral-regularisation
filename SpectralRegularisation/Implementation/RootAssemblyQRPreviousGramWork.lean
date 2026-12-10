module

public import SpectralRegularisation.Implementation.RootBatchQROperatorLowerWork
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation ContinuousLinearMap
open scoped InnerProduct Matrix.Norms.L2Operator BigOperators

/-- The column map of a rectangular matrix acts from the previous k
coefficients to the n-dimensional ambient space. -/
def columnMap {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanLin (𝕜:=ℂ) A).toContinuousLinearMap

theorem columnMap_adjoint {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ):
    columnMap Aᴴ=(columnMap A)†:=by
  unfold columnMap
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_toContinuousLinearMap]

theorem columnMap_gram {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ):
    (columnMap A)† ∘L columnMap A-ContinuousLinearMap.id ℂ _=
      Matrix.toEuclideanCLM (𝕜:=ℂ) (Aᴴ*A-1):=by
  rw [←columnMap_adjoint]
  ext x i
  change (Aᴴ *ᵥ (A *ᵥ (WithLp.ofLp x))) i-(WithLp.ofLp x) i=((Aᴴ*A-1) *ᵥ (WithLp.ofLp x)) i
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
  rfl

/-- A bound on the upper entries of the previous Gram matrix implies
the k-fold operator bound, including k=0. -/
theorem gram_bound_of_entries {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) {ε:ℝ} (hε:0≤ε)
    (up:∀ i j:Fin k,i≤j → ‖(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i j‖≤ε):
    ‖(columnMap A)† ∘L columnMap A-ContinuousLinearMap.id ℂ _‖≤(k:ℝ)*ε:=by
  let G:=Aᴴ*A-1
  have sym:G.IsHermitian:=(Matrix.isHermitian_conjTranspose_mul_self A).sub Matrix.isHermitian_one
  have allEntries (i j:Fin k):‖G i j‖≤ε:=by
    rcases le_total i j with ij|ji
    · exact up i j ij
    · rw [←sym.apply i j,norm_star]
      exact up j i ji
  have fr:frobeniusSquared G≤((k:ℝ)*ε)^2:=by
    unfold frobeniusSquared
    calc
      _ ≤ ∑ _:Fin k,∑ _:Fin k,ε^2:=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (allEntries i j) 2))
      _ = _:=by simp;ring
  have sq:=(operatorNorm_square_le_frobeniusSquared G).trans fr
  rw [columnMap_gram,Matrix.l2_opNorm_toEuclideanCLM]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp sq
end NLARootMixedQR
end
