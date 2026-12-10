module

/- Exact finite-order facts for Newton exp. No analytic convergence is used;
   divisibility by X^n means agreement of the first n coefficients. -/
public import SpectralRegularisation.Implementation.FormalLogExpWork
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

noncomputable section
namespace NLAFormalLogExpPrecision
open PowerSeries NLAFormalLogExp
variable {K : Type*} [CommRing K] [Algebra ℚ K]

theorem log_linear_factor : ∃ q : K⟦X⟧, PowerSeries.log K=X*q :=
  X_dvd_iff.mpr constantCoeff_log

theorem exp_linear_factor : ∃ q : K⟦X⟧, PowerSeries.exp K-1=X*q :=
  X_dvd_iff.mpr (by simp)

theorem log_second_order_factor : ∃ q : K⟦X⟧, PowerSeries.log K-X=X^2*q := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with h | h <;> subst i <;> norm_num [map_sub,coeff_log,coeff_X]

theorem exp_second_order_factor : ∃ q : K⟦X⟧, PowerSeries.exp K-1-X=X^2*q := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with h | h <;> subst i <;> norm_num [map_sub,coeff_exp,coeff_one,coeff_X]

theorem logOf_one_add_factor (u : K⟦X⟧) (hu : constantCoeff u=0) :
    ∃ q : K⟦X⟧, logOf (1+u)=u*q := by
  obtain ⟨q,hq⟩ := log_linear_factor (K := K)
  refine ⟨q.subst u,?_⟩
  have h := congrArg (fun s : K⟦X⟧ => s.subst u) hq
  rw [subst_mul (hasSubst_of_constant_zero u hu),subst_X (hasSubst_of_constant_zero u hu)] at h
  simpa only [logOf_eq,add_sub_cancel_left] using h

theorem expOf_sub_one_factor (u : K⟦X⟧) (hu : constantCoeff u=0) :
    ∃ q : K⟦X⟧, expOf u-1=u*q := by
  obtain ⟨q,hq⟩ := exp_linear_factor (K := K)
  refine ⟨q.subst u,?_⟩
  have hs := hasSubst_of_constant_zero u hu
  have h := congrArg (fun s : K⟦X⟧ => s.subst u) hq
  simpa only [subst_sub hs,subst_one u hs,subst_mul hs,subst_X hs,expOf] using h

theorem logOf_one_add_second_order (u : K⟦X⟧) (hu : constantCoeff u=0) :
    ∃ q : K⟦X⟧, logOf (1+u)-u=u^2*q := by
  obtain ⟨q,hq⟩ := log_second_order_factor (K := K)
  refine ⟨q.subst u,?_⟩
  have hs := hasSubst_of_constant_zero u hu
  have h := congrArg (fun s : K⟦X⟧ => s.subst u) hq
  simpa only [subst_sub hs,subst_mul hs,subst_pow hs,subst_X hs,logOf_eq,
    add_sub_cancel_left] using h

theorem expOf_sub_linear_second_order (u : K⟦X⟧) (hu : constantCoeff u=0) :
    ∃ q : K⟦X⟧, expOf u-1-u=u^2*q := by
  obtain ⟨q,hq⟩ := exp_second_order_factor (K := K)
  refine ⟨q.subst u,?_⟩
  have hs := hasSubst_of_constant_zero u hu
  have h := congrArg (fun s : K⟦X⟧ => s.subst u) hq
  simpa only [subst_sub hs,subst_mul hs,subst_pow hs,subst_X hs,subst_one u hs,expOf] using h

theorem logOf_precision (n : ℕ) (u : K⟦X⟧) (hu : constantCoeff u=0)
    (hOrder : (X : K⟦X⟧)^n ∣ u) : (X : K⟦X⟧)^n ∣ logOf (1+u) := by
  obtain ⟨q,hq⟩ := logOf_one_add_factor u hu
  rw [hq]
  exact dvd_mul_of_dvd_left hOrder q

theorem expOf_precision (n : ℕ) (u : K⟦X⟧) (hu : constantCoeff u=0)
    (hOrder : (X : K⟦X⟧)^n ∣ u) : (X : K⟦X⟧)^n ∣ expOf u-1 := by
  obtain ⟨q,hq⟩ := expOf_sub_one_factor u hu
  rw [hq]
  exact dvd_mul_of_dvd_left hOrder q

omit [Algebra ℚ K] in
theorem square_precision (n : ℕ) (u : K⟦X⟧) (hOrder : (X : K⟦X⟧)^n ∣ u) :
    (X : K⟦X⟧)^(2*n) ∣ u^2 := by
  obtain ⟨q,hq⟩ := hOrder
  refine ⟨q^2,?_⟩
  rw [hq,mul_pow,←pow_mul,Nat.mul_comm n 2]

theorem logOf_newton_error_precision (n : ℕ) (u : K⟦X⟧) (hu : constantCoeff u=0)
    (hOrder : (X : K⟦X⟧)^n ∣ u) : (X : K⟦X⟧)^(2*n) ∣ u-logOf (1+u) := by
  obtain ⟨q,hq⟩ := logOf_one_add_second_order u hu
  have h := dvd_mul_of_dvd_left (square_precision n u hOrder) q
  rw [←hq] at h
  simpa only [neg_sub] using dvd_neg.mpr h

end NLAFormalLogExpPrecision
