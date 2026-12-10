module

public import SpectralRegularisation.Implementation.RootBatchReferenceTransformedCellTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem reciprocal_tail_budget_four (n τ:ℕ):
    4*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n)<1/1000:=by
  let q:=Nat.clog 2 (2*n)
  let s:=taylorDepth τ n
  have cover:n≤(2:ℕ)^q:=by dsimp [q];have g:=Nat.le_pow_clog (by decide : 1<2) (2*n);omega
  have strict:12+q+τ < 3*s:=by dsimp [s,taylorDepth,q];omega
  have step:((2:ℕ)^q)*2^τ=2^(q+τ):=(pow_add _ _ _).symm
  have upper:4000*n*(2:ℕ)^τ < 8^s:=by
    calc
      _≤4096*(2^q)*2^τ:=Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) cover)
      _=2^(12+q+τ):=by rw [pow_add,pow_add];norm_num
      _<2^(3*s):=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 strict
      _=8^s:=by rw [pow_mul];norm_num
  have real:4000*(n:ℝ)*(2:ℝ)^τ < (8:ℝ)^s:=by exact_mod_cast upper
  change 4*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^s<1/1000
  rw [one_div,inv_pow]
  have positive:0<(8:ℝ)^s:=by positivity
  rw [←div_eq_mul_inv,div_lt_iff₀ positive];linarith

theorem amplified_tail_error_four {n τ:ℕ} {P error:ℝ} (pos:0<P)
    (estimate:error≤(4*Real.sqrt n)*(Real.sqrt n*(2:ℝ)^τ*P*(1/8:ℝ)^(taylorDepth τ n))):
    error<P/1000:=by
  have small:=mul_lt_mul_of_pos_right (reciprocal_tail_budget_four n τ) pos
  have square:Real.sqrt n*Real.sqrt n=(n:ℝ):=Real.mul_self_sqrt (Nat.cast_nonneg _)
  have eq:(4*Real.sqrt n)*(Real.sqrt n*(2:ℝ)^τ*P*(1/8:ℝ)^(taylorDepth τ n))=
      (4*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n))*P:=calc
    _=4*(Real.sqrt n*Real.sqrt n)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n)*P:=by ring
    _=_:=by rw [square]
  rw [eq] at estimate;linarith


theorem transformed_expansion_error_four {n d k r τ T:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (P:ℝ) (pos:0<P) (dim:d≤n)
    (low:∀ i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (R:EuclideanSpace ℂ (Fin d)→L[ℂ] EuclideanSpace ℂ (Fin k)) (op:‖R‖≤4*Real.sqrt n):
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
  apply amplified_tail_error_four pos
  rw [←map_sub]
  calc
    _≤‖R‖*‖y-f‖:=R.le_opNorm _
    _≤4*Real.sqrt n*(Real.sqrt n*((2:ℝ)^τ*P*e)):=mul_le_mul op vec (norm_nonneg _) (by positivity)
    _=_:=by dsimp [e];ring

end NLARootBatch.MomentGeometry
end
