module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellReciprocalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

def taylorDepth (τ n:ℕ):ℕ:=128*(τ+Nat.clog 2 (2*n)+20)

theorem reciprocal_tail_budget (n τ:ℕ):
    3*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n)<1/1000:=by
  let q:=Nat.clog 2 (2*n)
  let s:=taylorDepth τ n
  have cover:n≤(2:ℕ)^q:=by dsimp [q];have g:=Nat.le_pow_clog (by decide : 1<2) (2*n);omega
  have strict:12+q+τ < 3*s:=by dsimp [s,taylorDepth,q];omega
  have step:((2:ℕ)^q)*2^τ=2^(q+τ):=(pow_add _ _ _).symm
  have upper:3000*n*(2:ℕ)^τ < 8^s:=by
    calc
      _≤4096*(2^q)*2^τ:=Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) cover)
      _=2^(12+q+τ):=by rw [pow_add,pow_add];norm_num
      _<2^(3*s):=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).2 strict
      _=8^s:=by rw [pow_mul];norm_num
  have real:3000*(n:ℝ)*(2:ℝ)^τ < (8:ℝ)^s:=by exact_mod_cast upper
  change 3*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^s<1/1000
  rw [one_div,inv_pow]
  have positive:0<(8:ℝ)^s:=by positivity
  rw [←div_eq_mul_inv,div_lt_iff₀ positive];linarith

theorem amplified_tail_error {n τ:ℕ} {P error:ℝ} (pos:0<P)
    (estimate:error≤(3*Real.sqrt n)*(Real.sqrt n*(2:ℝ)^τ*P*(1/8:ℝ)^(taylorDepth τ n))):
    error<P/1000:=by
  have small:=mul_lt_mul_of_pos_right (reciprocal_tail_budget n τ) pos
  have square:Real.sqrt n*Real.sqrt n=(n:ℝ):=Real.mul_self_sqrt (Nat.cast_nonneg _)
  have eq:(3*Real.sqrt n)*(Real.sqrt n*(2:ℝ)^τ*P*(1/8:ℝ)^(taylorDepth τ n))=
      (3*(n:ℝ)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n))*P:=calc
    _=3*(Real.sqrt n*Real.sqrt n)*(2:ℝ)^τ*(1/8:ℝ)^(taylorDepth τ n)*P:=by ring
    _=_:=by rw [square]
  rw [eq] at estimate;linarith

end NLARootBatch.MomentGeometry
end
