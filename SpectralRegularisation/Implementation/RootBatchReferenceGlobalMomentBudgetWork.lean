module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorBudgetWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

def momentPrecision (τ n:ℕ):ℕ:=4096*(τ+Nat.clog 2 (2*n)+64)

theorem manuscript_moment_budget (n τ:ℕ):
    (2:ℝ)^(4*τ+67)*(n:ℝ)^6*(taylorDepth τ n+1:ℕ)^2*(τ+14+1:ℕ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹<1/1000:=by
  let q:=Nat.clog 2 (2*n)
  let J:=τ+q+64
  let s:=taylorDepth τ n
  have jq:q≤J:=by dsimp [J];omega
  have tau:τ≤J:=by dsimp [J];omega
  have jp:J≤(2:ℕ)^J:=Nat.le_of_lt J.lt_two_pow_self
  have nq:n≤(2:ℕ)^q:=by dsimp [q];have h:=Nat.le_pow_clog (by decide : 1<2) (2*n);omega
  have nb:n≤(2:ℕ)^J:=nq.trans (Nat.pow_le_pow_right (by decide) jq)
  have sd:s+1≤(2:ℕ)^(J+8):=by
    rw [pow_add];norm_num
    dsimp [s,taylorDepth,J,q] at jp ⊢
    omega
  have td:τ+14+1≤(2:ℕ)^J:=by apply le_trans _ jp;dsimp [J];omega
  have bound:1000*(2:ℕ)^(4*τ+67)*n^6*(s+1)^2*(τ+14+1)^2 < 2^(momentPrecision τ n):=by
    calc
      _≤2^10*2^(4*J+67)*(2^J)^6*(2^(J+8))^2*(2^J)^2:=by
        gcongr
        · decide
      _=2^(10+(4*J+67)+J*6+(J+8)*2+J*2):=by simp only [pow_add,pow_mul]
      _<_:=by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).2
        dsimp [momentPrecision,J,q];omega
  have real:1000*(2:ℝ)^(4*τ+67)*(n:ℝ)^6*((s+1:ℕ):ℝ)^2*((τ+14+1:ℕ):ℝ)^2 < 2^(momentPrecision τ n):=by exact_mod_cast bound
  have pos:0<(2:ℝ)^(momentPrecision τ n):=by positivity
  rw [←div_eq_mul_inv,div_lt_iff₀ pos]
  change _<_ at real
  dsimp [s] at real
  linarith only [real]

end NLARootBatch.MomentGeometry
end
