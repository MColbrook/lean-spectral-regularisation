module

public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedDyadicResidualWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDyadicErrorsWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
variable {U E:Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual two computed subtraction vectors alone give the rounding
hypothesis of the paper's biorthogonal distance argument. -/
theorem rounded_residual_from_products {n:ℕ} (x x':Fin n→E) (dual:Fin n→E →L[ℂ] ℂ)
    (precision:Fin n→ℕ) (j:Fin n) (Q:U →L[ℂ] E) (a₁ a₂:U) (y₁ y₂:E)
    (biorthogonal:∀ i k,dual i (x k)=if i=k then 1 else 0)
    (descending:∀ i,i < j → precision j≤precision i)
    (dual_bound:∀ i,‖dual i‖ ≤ ((2^(precision i):ℕ):ℝ))
    (previous:∀ i,i < j → ‖x' i-x i‖ ≤ 1/(((2^(precision i):ℕ):ℝ))^8)
    (budget:(2*n)^4≤2^(precision j))
    (in_span:Q (a₁+a₂)∈Submodule.span ℂ (x' '' {i:Fin n|i < j})) :
    let s := ((2:ℝ)^(precision j))⁻¹;
    (‖y₁ - Q a₁‖ ≤ s ^ 20) → (‖y₂ - Q a₂‖ ≤ s ^ 20) → (4/5:ℝ) * s ≤ ‖x j - y₁ - y₂‖ := by
  intro s y1 y2
  have npos:1≤n:=by have hi:=j.isLt;omega
  obtain ⟨ps,tiny,_⟩:=precision_floor npos budget
  change 0<s at ps
  change s≤1/16 at tiny
  have r1:‖Q a₁-y₁‖ ≤ s^20:=by rwa [norm_sub_rev]
  have r2:‖Q a₂-y₂‖ ≤ s^20:=by rwa [norm_sub_rev]
  have sum:‖(x j-y₁-y₂)-(x j-Q (a₁+a₂))‖ ≤ 2*s^20:=by
    have eq:(x j-y₁-y₂)-(x j-Q (a₁+a₂))=(Q a₁-y₁)+(Q a₂-y₂):=by rw [map_add];abel
    rw [eq]
    exact (norm_add_le _ _).trans (by linarith only [r1,r2])
  have d2:2*s^2≤1:=by
    have h:=mul_le_mul_of_nonneg_right tiny ps.le
    nlinarith only [h,tiny]
  have d18:=mul_le_mul_of_nonneg_right d2 (pow_nonneg ps.le 18)
  have bound:‖(x j-y₁-y₂)-(x j-Q (a₁+a₂))‖ ≤ s^18:=sum.trans (by nlinarith only [d18])
  have pc:((2^(precision j):ℕ):ℝ)=(2:ℝ)^(precision j):=by norm_cast
  have h:2*n≤(2*n)^4:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega:0<2*n) (by decide:1≤4)
  have floor:=Nat.clog_le_of_le_pow (h.trans budget)
  have diff:‖(x j-y₁-y₂)-(x j-Q (a₁+a₂))‖ ≤ 1/(((2^(precision j):ℕ):ℝ))^18:=by
    rw [pc];simpa only [s,one_div,inv_pow] using bound
  have away:=NLARootBatch.MixedQRGeometry.dyadic_residual_lower_bound x x' dual precision j biorthogonal descending dual_bound
    previous floor (Q (a₁+a₂)) (x j-y₁-y₂) in_span diff
  simpa only [pc,s,div_eq_mul_inv] using away
end NLARootMixedQR
end
