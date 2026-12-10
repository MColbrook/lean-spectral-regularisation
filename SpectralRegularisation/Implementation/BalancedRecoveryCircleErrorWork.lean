module

public import SpectralRegularisation.Implementation.BalancedRecoveryCircleProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryBackIdentityWork

@[expose] public section

/-! Source coefficient bits for the same model returned by the physical code.
The error premise is a mathematical consequence of its executed Laurent row. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCircleError
open Polynomial NLAPolynomialCoefficientL1 NLABalancedRecoveryCircleProgram
  NLABalancedRecoveryBackProgram NLABalancedRecoveryBackIdentity
  NLABalancedRecoveryFactorAccuracy NLAFactorAffineIdentity
open scoped BigOperators

theorem prefix_power_sum (m k j : ℕ) (hk : k ≤ m) (roots : Fin m→ℂ) :
    (∑ i:Fin m,if i.val<k then roots i^j else 0)=
      ∑ i:Fin k,roots (Fin.castLE hk i)^j := by
  classical
  rw [←Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _=>Fin.castLE hk i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact i.isLt
  · intro i hi l hl heq
    apply Fin.ext
    exact congrArg (fun t:Fin m=>t.val) heq
  · intro i hi
    have hik : i.val<k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val,hik⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    rfl
  · intro i hi
    rfl

theorem prefix_tail_accuracy (bits m k : ℕ) (hk : k<m) (row : ℂ[X]) (roots : Fin m→ℂ)
    (hError : ∀ j<m,‖row.coeff j-∑ i:Fin m,if i.val<k then roots i^j else 0‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1))) :
    ∀ j<k,‖row.coeff (j+1)-∑ i:Fin k,roots (Fin.castLE (le_of_lt hk) i)^(j+1)‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)) := by
  intro j hj
  have h:=hError (j+1) (by omega)
  rw [prefix_power_sum m k (j+1) (le_of_lt hk) roots] at h
  exact h

theorem innerModel_error (bits m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (row : ℂ[X])
    (hError : ∀ j<k,‖row.coeff (j+1)-∑ i,a i^(j+1)‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)))
    (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16) :
    coeffNorm (innerModel k c r row-∏ i,(X-C (c+(r:ℂ)*a i))) ≤
      (1/2:ℝ)^(bits+20*m+20) := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast ne_of_gt hr
  have hNormR : ‖(r:ℂ)‖ ≤ 16 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hr16
  have hError' : ∀ j<k,‖row.divX.coeff j-∑ i,a i^(j+1)‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)) := by simpa only [coeff_divX] using hError
  have h:=affine_recovered_factor_error bits m k hk a ha row.divX hError' c (r:ℂ) hc hNormR
  rw [affineBack_rootProduct a c (r:ℂ) hrC] at h
  unfold innerModel backPolynomial
  rw [normalizedBack_eq_affineBack k c r (ne_of_gt hr) _
    (le_of_eq (factorFromTail_natDegree k row.divX))]
  exact h

theorem innerModel_root_norm (bits m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (row : ℂ[X])
    (hError : ∀ j<k,‖row.coeff (j+1)-∑ i,a i^(j+1)‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)))
    (c : ℂ) (r : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16)
    (hUnit : ∀ i,‖c+(r:ℂ)*a i‖ ≤ 1) (z : ℂ) (hz : (innerModel k c r row).IsRoot z) : ‖z‖<2 := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast ne_of_gt hr
  have hNormR : ‖(r:ℂ)‖ ≤ 16 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hr16
  have hError' : ∀ j<k,‖row.divX.coeff j-∑ i,a i^(j+1)‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)) := by simpa only [coeff_divX] using hError
  unfold innerModel backPolynomial at hz
  rw [normalizedBack_eq_affineBack k c r (ne_of_gt hr) _
    (le_of_eq (factorFromTail_natDegree k row.divX))] at hz
  exact affine_recovered_factor_root_norm bits m k hk a ha row.divX hError' c (r:ℂ) hc hNormR hrC hUnit z hz

theorem source_error_le_conservative_allowance (bits m : ℕ) :
    (1/2:ℝ)^(bits+20*m+20) ≤ (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20) := by
  have h : (1:ℝ) ≤ 2^(4*m) := by
    simpa only [pow_zero] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.zero_le (4*m))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (1/2:ℝ)^(bits+20*m+20) by positivity)

end NLABalancedRecoveryCircleError
end
