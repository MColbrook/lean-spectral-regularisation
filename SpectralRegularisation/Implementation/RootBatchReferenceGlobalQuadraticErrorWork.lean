module

public import SpectralRegularisation.Implementation.RootBatchReferenceGlobalMomentBudgetWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentCorollariesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
open NLALocalIterationMixedMomentContraction

/-- R can be complex and the computed Gram matrix need not be Hermitian.
The error bound covers all stored entries, including the singleton and zero padding. -/
theorem manuscript_quadratic_error {n τ k d m:ℕ}
    (R:Fin k→Fin d→ℂ) (F:Fin d→Fin m→ℂ) (M:Fin m→Fin m→ℂ) (c:Fin m→ℂ)
    (P:ℝ) (pos:0<P)
    (size:m≤2^14*n*(taylorDepth τ n+1)*(τ+14+1))
    (weight:∀ j,‖c j‖≤(2:ℝ)^(2*τ+16)*n*P)
    (entries:∀ j l,‖M j l-gramMoment R F j l‖≤128*(n:ℝ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹):
    |(quadraticForm M c).re-vectorSquare (synthesizedVector R F c)|<P^2/1000:=by
  let s:=taylorDepth τ n
  let e:=((2:ℝ)^(momentPrecision τ n))⁻¹
  let A:ℝ:=2^(2*τ+16)*n*P
  have ep:0≤e:=by dsimp [e];positivity
  have an:0≤A:=by dsimp [A];positivity
  have first:=bounded_coefficients_error R F M c (128*(n:ℝ)^2*e) A (by positivity) an entries weight
  have cast:(m:ℝ)≤(2:ℝ)^14*n*((s+1:ℕ):ℝ)*((τ+14+1:ℕ):ℝ):=by exact_mod_cast size
  have sq:=pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) an) (mul_le_mul_of_nonneg_right cast an) 2
  have eq:(2:ℝ)^(4*τ+67)=((2:ℝ)^(2*τ+16))^2*2^35:=by
    rw [←pow_mul,←pow_add];congr 1;omega
  calc
    _≤128*(n:ℝ)^2*e*((2^14*n*((s+1:ℕ):ℝ)*((τ+14+1:ℕ):ℝ))*A)^2:=
       first.trans (mul_le_mul_of_nonneg_left sq (by positivity))
    _=((2:ℝ)^(4*τ+67)*n^6*((s+1:ℕ):ℝ)^2*((τ+14+1:ℕ):ℝ)^2*e)*P^2:=by
       rw [eq];dsimp [A];ring
    _<_:=by
      have h:=mul_lt_mul_of_pos_right (manuscript_moment_budget n τ) (sq_pos_of_pos pos)
      simpa [s,e,div_eq_mul_inv,mul_comm] using h
end NLARootBatch.MomentGeometry
end
