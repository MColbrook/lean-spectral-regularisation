module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open scoped BigOperators
variable {n:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The original dual rows recover the coefficients of Xy even when its
Euclidean norm is much smaller than the sum of its column contributions. -/
theorem weighted_column_reconstruction (x z:Fin n→E) (w:Fin n→E →L[ℂ] ℂ)
    (eps:Fin n→ℝ) (biorth:∀ i j,w i (x j)=if i=j then 1 else 0)
    (approx:∀ i,‖z i-x i‖≤eps i) (y:Fin n→ℂ):
    ‖(∑ i:Fin n,y i • z i)-(∑ i:Fin n,y i • x i)‖≤
      (∑ i:Fin n,eps i*‖w i‖)*‖∑ i:Fin n,y i • x i‖:=by
  classical
  let v:=∑ i:Fin n,y i • x i
  have coefficient (i:Fin n):w i v=y i:=by
    simp [v,map_sum,map_smul,biorth,smul_eq_mul]
  have each (i:Fin n):‖y i • (z i-x i)‖≤eps i*‖w i‖*‖v‖:=by
    have bound:‖y i‖≤‖w i‖*‖v‖:=by rw [←coefficient i];exact (w i).le_opNorm v
    rw [norm_smul]
    have e:=mul_le_mul bound (approx i) (norm_nonneg _) (by positivity)
    linarith only [e]
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  calc
    _ ≤ ∑ i:Fin n,‖y i • (z i-x i)‖:=norm_sum_le _ _
    _ ≤ ∑ i:Fin n,eps i*‖w i‖*‖v‖:=Finset.sum_le_sum (fun i _=>each i)
    _ = _:=by rw [Finset.sum_mul]
end NLARootMixedQR
end
