module

/- Finite ordinary-coefficient integration used by the forthcoming
   Brent--Kung logarithm/exponential routines. The checked Newton truncation
   interface is reused without new credit. No machine or exp oracle. -/
public import SpectralRegularisation.Implementation.NewtonReciprocalWork
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace NLAPolynomialPrefixIntegral
open Polynomial NLANewtonReciprocal
variable {K : Type*} [Field K] [CharZero K]

def integratePrefix (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range n, monomial (i+1) (p.coeff i/((i+1:ℕ):K))

theorem coeff_zero (n : ℕ) (p : K[X]) : (integratePrefix n p).coeff 0=0 := by
  classical
  simp [integratePrefix,finsetSum_coeff,coeff_monomial]

theorem coeff_succ (n i : ℕ) (p : K[X]) :
    (integratePrefix n p).coeff (i+1)=if i<n then p.coeff i/((i+1:ℕ):K) else 0 := by
  classical
  simp [integratePrefix,finsetSum_coeff,coeff_monomial]

theorem integratePrefix_degree (n : ℕ) (p : K[X]) :
    (integratePrefix n p).degree<((n+1:ℕ):WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).2
  intro i hi
  cases i with
  | zero => exact coeff_zero n p
  | succ i => rw [coeff_succ,if_neg (by omega)]

theorem integratePrefix_zero_count (p : K[X]) : integratePrefix 0 p=0 := by
  simp [integratePrefix]

theorem integratePrefix_truncate_input (n : ℕ) (p : K[X]) :
    integratePrefix n (truncate n p)=integratePrefix n p := by
  ext i
  cases i with
  | zero => rw [coeff_zero,coeff_zero]
  | succ i =>
    rw [coeff_succ,coeff_succ]
    by_cases hi : i<n
    · rw [if_pos hi,if_pos hi,truncate_coeff_below n p i hi]
    · rw [if_neg hi,if_neg hi]

theorem derivative_integratePrefix (n : ℕ) (p : K[X]) :
    (integratePrefix n p).derivative=truncate n p := by
  ext i
  rw [Polynomial.coeff_derivative,coeff_succ,truncate_coeff]
  by_cases hi : i<n
  · rw [if_pos hi,if_pos hi]
    have hNe : ((i+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero i
    simpa only [Nat.cast_add,Nat.cast_one] using div_mul_cancel₀ (p.coeff i) hNe
  · simp [hi]

theorem derivative_integratePrefix_of_degree (n : ℕ) (p : K[X]) (hp : p.degree<(n:WithBot ℕ)) :
    (integratePrefix n p).derivative=p := by
  rw [derivative_integratePrefix,truncate_eq_self n p hp]

theorem integratePrefix_derivative (n : ℕ) (p : K[X]) :
    integratePrefix n p.derivative=truncate (n+1) p-C (p.coeff 0) := by
  ext i
  cases i with
  | zero => simp [coeff_zero,coeff_sub,truncate_coeff]
  | succ i =>
    rw [coeff_succ,coeff_sub,truncate_coeff,coeff_C]
    rw [if_neg (by omega : i+1≠0),sub_zero]
    by_cases hi : i<n
    · rw [if_pos hi,if_pos (by omega : i+1<n+1),Polynomial.coeff_derivative]
      have hNe : ((i+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero i
      simpa only [Nat.cast_add,Nat.cast_one] using mul_div_cancel_right₀ (p.coeff (i+1)) hNe
    · rw [if_neg hi,if_neg (by omega : ¬i+1<n+1)]

theorem equal_prefix_of_derivative_prefix (n : ℕ) (p q : K[X])
    (hConstant : p.coeff 0=q.coeff 0) (hDerivative : truncate n p.derivative=truncate n q.derivative) :
    truncate (n+1) p=truncate (n+1) q := by
  have h := congrArg (integratePrefix n) hDerivative
  rw [integratePrefix_truncate_input,integratePrefix_truncate_input,integratePrefix_derivative,
    integratePrefix_derivative,hConstant] at h
  simpa only [sub_add_cancel] using congrArg (fun r : K[X] => r+C (q.coeff 0)) h

end NLAPolynomialPrefixIntegral
