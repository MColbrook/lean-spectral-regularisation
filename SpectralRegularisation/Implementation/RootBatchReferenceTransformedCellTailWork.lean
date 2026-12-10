module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

theorem euclidean_component_bound {d n:ℕ} (v:EuclideanSpace ℂ (Fin d)) (B:ℝ)
    (nonneg:0≤B) (dim:d≤n) (bound:∀ j,‖v j‖≤B):‖v‖≤Real.sqrt n*B:=by
  have sq:‖v‖^2≤∑ _j:Fin d,B^2:=by
    rw [EuclideanSpace.norm_sq_eq];apply Finset.sum_le_sum;intro j _
    exact pow_le_pow_left₀ (norm_nonneg _) (bound j) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sq
  have mono:=mul_le_mul_of_nonneg_right (show (d:ℝ)≤n by exact_mod_cast dim) (sq_nonneg B)
  have right:(Real.sqrt n*B)^2=(n:ℝ)*B^2:=by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) nonneg)).mp (right ▸ sq.trans mono)

theorem transformed_expansion_error {n d k r τ T:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (P:ℝ) (pos:0<P) (dim:d≤n)
    (low:∀ i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (R:EuclideanSpace ℂ (Fin d)→L[ℂ] EuclideanSpace ℂ (Fin k)) (op:‖R‖≤3*Real.sqrt n):
    let y:=WithLp.toLp 2 (lowCoordinate x U c z)
    let f:=WithLp.toLp 2 (expandedCoordinate x U c z T (taylorDepth τ n))
    ‖R y-R f‖<P/1000:=by
  intro y f
  let e:=(1/8:ℝ)^(taylorDepth τ n)
  have ep:0≤e:=by positivity
  have each(i:Fin d):‖(y-f) i‖≤(2:ℝ)^τ*P*e:=by
    have hh:=expanded_coordinate_error x U c z T (taylorDepth τ n) i
    have mult:=mul_le_mul_of_nonneg_left (low i) ep
    change ‖lowCoordinate x U c z i-expandedCoordinate x U c z T (taylorDepth τ n) i‖≤_
    change ‖lowCoordinate x U c z i-expandedCoordinate x U c z T (taylorDepth τ n) i‖≤e*‖lowCoordinate x U c z i‖ at hh
    exact hh.trans (mult.trans_eq (mul_comm _ _))
  have eb:0≤(2:ℝ)^τ*P*e:=by positivity
  have vec:=euclidean_component_bound (y-f) ((2:ℝ)^τ*P*e) eb dim each
  apply amplified_tail_error pos
  rw [←map_sub]
  calc
    _≤‖R‖*‖y-f‖:=R.le_opNorm _
    _≤3*Real.sqrt n*(Real.sqrt n*((2:ℝ)^τ*P*e)):=mul_le_mul op vec (norm_nonneg _) (by positivity)
    _=_:=by dsimp [e];ring
end NLARootBatch.MomentGeometry
end
