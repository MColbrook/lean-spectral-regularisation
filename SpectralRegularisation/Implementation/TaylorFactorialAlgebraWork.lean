module

/- Factorial scaling for a field-only fast Taylor translation.
   Reuses Mathlib Polynomial.taylor (Johan Commelin, 2021, Apache2),
   Hasse derivatives and Nat.choose_mul_factorial_mul_factorial. This is
   algebra only: factorials and powers will be produced by charged loops. -/
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace NLATaylorFactorialAlgebra
open Polynomial
open scoped BigOperators

def factorialScalar (n : ℕ) : ℂ := n.factorial
def exponentialCoeff (c : ℂ) (n : ℕ) : ℂ := c^n/factorialScalar n

theorem factorialScalar_ne_zero (n : ℕ) : factorialScalar n ≠ 0 := by
  unfold factorialScalar
  exact_mod_cast Nat.factorial_ne_zero n

theorem successorScalar_ne_zero (n : ℕ) : ((n+1:ℕ):ℂ) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

theorem factorialScalar_zero : factorialScalar 0 = 1 := by simp [factorialScalar]

theorem factorialScalar_succ (n : ℕ) : factorialScalar (n+1) = factorialScalar n*((n+1:ℕ):ℂ) := by
  simp only [factorialScalar,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem exponentialCoeff_zero (c : ℂ) : exponentialCoeff c 0 = 1 := by
  simp [exponentialCoeff,factorialScalar]

theorem exponentialCoeff_succ (c : ℂ) (n : ℕ) :
    exponentialCoeff c (n+1) = exponentialCoeff c n*c/((n+1:ℕ):ℂ) := by
  rw [exponentialCoeff,exponentialCoeff,factorialScalar_succ,pow_succ]
  field_simp [factorialScalar_ne_zero n,successorScalar_ne_zero n]

theorem choose_factorial_ratio (i j : ℕ) (hji : j ≤ i) :
    (i.choose j:ℂ) = factorialScalar i/(factorialScalar j*factorialScalar (i-j)) := by
  apply (eq_div_iff (mul_ne_zero (factorialScalar_ne_zero j) (factorialScalar_ne_zero (i-j)))).mpr
  unfold factorialScalar
  have h := Nat.choose_mul_factorial_mul_factorial hji
  have hc : (i.choose j:ℂ)*(j.factorial:ℂ)*((i-j).factorial:ℂ) = (i.factorial:ℂ) := by exact_mod_cast h
  simpa only [mul_assoc] using hc

theorem weighted_term (p : ℂ[X]) (c : ℂ) (i j : ℕ) (hji : j ≤ i) :
    p.coeff i*factorialScalar i*c^(i-j)/(factorialScalar (i-j)*factorialScalar j) =
      (i.choose j:ℂ)*p.coeff i*c^(i-j) := by
  rw [choose_factorial_ratio i j hji]
  ring

theorem taylor_coeff_support (p : ℂ[X]) (c : ℂ) (j : ℕ) :
    (Polynomial.taylor c p).coeff j =
      ∑ i ∈ p.support, ((i.choose j:ℂ)*p.coeff i)*c^(i-j) := by
  rw [Polynomial.taylor_coeff,Polynomial.hasseDeriv_apply]
  simp only [Polynomial.sum_def,Polynomial.eval_finset_sum,Polynomial.eval_monomial]

theorem taylor_coeff_factorial_sum (p : ℂ[X]) (c : ℂ) (j : ℕ) :
    (Polynomial.taylor c p).coeff j = ∑ i ∈ p.support,
      if j ≤ i then p.coeff i*factorialScalar i*c^(i-j)/
        (factorialScalar (i-j)*factorialScalar j) else 0 := by
  rw [taylor_coeff_support]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hji : j ≤ i
  · rw [if_pos hji,weighted_term p c i j hji]
  · rw [if_neg hji,Nat.choose_eq_zero_of_lt (by omega : i < j)]
    simp

end NLATaylorFactorialAlgebra
end
