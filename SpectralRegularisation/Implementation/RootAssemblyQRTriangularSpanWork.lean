module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonzero triangular diagonal identifies the span of the actual Q
columns with the span of their computed reconstructions. This includes k=0. -/
theorem previous_reconstructed_span {k:ℕ} (Q:EuclideanSpace ℂ (Fin k) →L[ℂ] E)
    (R:Matrix (Fin k) (Fin k) ℂ) (S:Set E) (upper:R.IsUpperTriangular)
    (diagonal:∀ i:Fin k,R i i≠0)
    (columns:∀ i:Fin k,Q (Matrix.toEuclideanCLM (𝕜:=ℂ) R (EuclideanSpace.basisFun (Fin k) ℂ i))∈S)
    (a:EuclideanSpace ℂ (Fin k)) : Q a∈Submodule.span ℂ S:=by
  have det:R.det≠0:=by rw [Matrix.det_of_isUpperTriangular upper];exact Finset.prod_ne_zero_iff.mpr (fun i _=>diagonal i)
  have inv:R*R⁻¹=1:=Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr det)
  let T:=Matrix.toEuclideanCLM (n:=Fin k) (𝕜:=ℂ)
  let w:=T R⁻¹ a
  have back:T R w=a:=by
    change (T R*T R⁻¹) a=a
    rw [←map_mul,inv,map_one];rfl
  let B:=EuclideanSpace.basisFun (Fin k) ℂ
  have expanded:Q (T R w)=∑ i:Fin k, (B.repr w i) • Q (T R (B i)):=by
    nth_rw 1 [←B.sum_repr w]
    simp only [map_sum,map_smul]
  rw [←back,expanded]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (columns i)))
end NLARootMixedQR
end
