module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite-polynomial Newton reciprocal algebra. All approximants are defined
by an explicit recurrence using ordinary polynomial products and truncation.
This file does not assume an inverse-coefficient witness or a multiplication
backend, and makes no machine-execution or fast-cost claim. -/

noncomputable section

namespace NLANewtonReciprocal

open Polynomial

variable {K : Type*} [Field K]

def truncate (n : ℕ) (p : K[X]) : K[X] := p %ₘ X ^ n

def ReciprocalPrecision (n : ℕ) (f g : K[X]) : Prop := X ^ n ∣ 1 - f * g

theorem truncate_degree (n : ℕ) (p : K[X]) : (truncate n p).degree < (n : WithBot ℕ) := by
  simpa [truncate] using degree_modByMonic_lt p (monic_X_pow n)

theorem truncate_difference (n : ℕ) (p : K[X]) : X ^ n ∣ p - truncate n p := by
  refine ⟨p /ₘ X ^ n, ?_⟩
  rw [sub_eq_iff_eq_add]
  simpa only [truncate, add_comm] using (modByMonic_add_div p (X ^ n)).symm

theorem truncate_coeff_below (n : ℕ) (p : K[X]) (i : ℕ) (hi : i < n) :
    (truncate n p).coeff i = p.coeff i := by
  have h := (X_pow_dvd_iff.mp (truncate_difference n p)) i hi
  exact (sub_eq_zero.mp (by simpa only [coeff_sub] using h)).symm

theorem truncate_coeff_above (n : ℕ) (p : K[X]) (i : ℕ) (hi : n ≤ i) :
    (truncate n p).coeff i = 0 :=
  (degree_lt_iff_coeff_zero (truncate n p) n).mp (truncate_degree n p) i hi

theorem truncate_coeff (n : ℕ) (p : K[X]) (i : ℕ) :
    (truncate n p).coeff i = if i < n then p.coeff i else 0 := by
  by_cases hi : i < n
  · rw [if_pos hi]
    exact truncate_coeff_below n p i hi
  · rw [if_neg hi]
    exact truncate_coeff_above n p i (by omega)

theorem truncate_zero_count (p : K[X]) : truncate 0 p = 0 := by
  ext i
  simp [truncate_coeff]

theorem truncate_eq_self (n : ℕ) (p : K[X]) (hp : p.degree < (n : WithBot ℕ)) :
    truncate n p = p := by
  ext i
  by_cases hi : i < n
  · exact truncate_coeff_below n p i hi
  · rw [truncate_coeff_above n p i (by omega)]
    exact ((degree_lt_iff_coeff_zero p n).mp hp i (by omega)).symm

theorem truncate_idempotent (n : ℕ) (p : K[X]) : truncate n (truncate n p) = truncate n p :=
  truncate_eq_self n (truncate n p) (truncate_degree n p)

theorem precision_coeff (n : ℕ) (f g : K[X]) (h : ReciprocalPrecision n f g)
    (i : ℕ) (hi : i < n) : (f * g).coeff i = (1 : K[X]).coeff i := by
  have hc := (X_pow_dvd_iff.mp h) i hi
  exact (sub_eq_zero.mp (by simpa only [coeff_sub] using hc)).symm

theorem precision_truncate_product (n : ℕ) (f g : K[X]) (h : ReciprocalPrecision n f g) :
    truncate n (f * g) = truncate n 1 := by
  ext i
  by_cases hi : i < n
  · simp only [truncate_coeff, if_pos hi, precision_coeff n f g h i hi]
  · simp only [truncate_coeff, if_neg hi]

theorem truncate_one (n : ℕ) (hn : 0 < n) : truncate n (1 : K[X]) = 1 := by
  apply truncate_eq_self
  simpa only [degree_one] using (show (0 : WithBot ℕ) < (n : WithBot ℕ) by exact_mod_cast hn)

theorem precision_mod_product (n : ℕ) (f g : K[X]) (hn : 0 < n)
    (h : ReciprocalPrecision n f g) : truncate n (f * g) = 1 := by
  rw [precision_truncate_product n f g h, truncate_one n hn]

theorem precision_weaken (n m : ℕ) (f g : K[X]) (hnm : n ≤ m)
    (h : ReciprocalPrecision m f g) : ReciprocalPrecision n f g := by
  have hPower : (X : K[X]) ^ n ∣ X ^ m := by
    refine ⟨X ^ (m - n), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hnm]
  exact dvd_trans hPower h

theorem precision_truncate (n : ℕ) (f g : K[X]) (h : ReciprocalPrecision n f g) :
    ReciprocalPrecision n f (truncate n g) := by
  change X ^ n ∣ 1 - f * truncate n g
  rw [show 1 - f * truncate n g = (1 - f * g) + f * (g - truncate n g) by ring]
  exact dvd_add h (dvd_mul_of_dvd_right (truncate_difference n g) f)

/-- Multiplication by a computed reciprocal recovers the actual finite
prefix of a congruent dividend; this is the later reversal-division step. -/
theorem reciprocal_action (n : ℕ) (f g a b : K[X])
    (h : ReciprocalPrecision n f g) (hab : X ^ n ∣ a - f * b) :
    truncate n (a * g) = truncate n b := by
  have hNegative : X ^ n ∣ f * g - 1 := by
    simpa only [neg_sub] using (dvd_neg.mpr h : X ^ n ∣ -(1 - f * g))
  have hDifference : X ^ n ∣ a * g - b := by
    convert dvd_add (dvd_mul_of_dvd_left hab g) (dvd_mul_of_dvd_right hNegative b) using 1 <;> ring
  exact modByMonic_eq_of_dvd_sub (monic_X_pow n) hDifference

def newtonStep (f : K[X]) (n : ℕ) (g : K[X]) : K[X] :=
  truncate (2 * n) (g * (2 - f * g))

theorem residual_square (f g : K[X]) : 1 - f * (g * (2 - f * g)) = (1 - f * g) ^ 2 := by
  ring

theorem residual_square_precision (n : ℕ) (f g : K[X]) (h : ReciprocalPrecision n f g) :
    X ^ (2 * n) ∣ (1 - f * g) ^ 2 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a ^ 2, ?_⟩
  rw [ha, mul_pow, ← pow_mul, Nat.mul_comm n 2]

theorem newtonStep_precision (n : ℕ) (f g : K[X]) (h : ReciprocalPrecision n f g) :
    ReciprocalPrecision (2 * n) f (newtonStep f n g) := by
  have hSquare := residual_square_precision n f g h
  have hUntruncated : X ^ (2 * n) ∣ 1 - f * (g * (2 - f * g)) := by
    rw [residual_square]
    exact hSquare
  have hDifference := truncate_difference (2 * n) (g * (2 - f * g))
  change X ^ (2 * n) ∣ 1 - f * truncate (2 * n) (g * (2 - f * g))
  rw [show 1 - f * truncate (2 * n) (g * (2 - f * g)) =
      (1 - f * (g * (2 - f * g))) + f * ((g * (2 - f * g)) - truncate (2 * n) (g * (2 - f * g))) by ring]
  exact dvd_add hUntruncated (dvd_mul_of_dvd_right hDifference f)

theorem newtonStep_degree (n : ℕ) (f g : K[X]) :
    (newtonStep f n g).degree < ((2 * n : ℕ) : WithBot ℕ) :=
  truncate_degree (2 * n) (g * (2 - f * g))

theorem initial_precision (f : K[X]) (hf : f.coeff 0 ≠ 0) :
    ReciprocalPrecision 1 f (C (f.coeff 0)⁻¹) := by
  change X ^ 1 ∣ 1 - f * C (f.coeff 0)⁻¹
  rw [pow_one, X_dvd_iff]
  simp [hf]

def inverseApprox (f : K[X]) : ℕ → K[X]
  | 0 => C (f.coeff 0)⁻¹
  | k + 1 => newtonStep f (2 ^ k) (inverseApprox f k)

theorem inverseApprox_recurrence (f : K[X]) (k : ℕ) :
    inverseApprox f (k + 1) =
      truncate (2 ^ (k + 1)) (inverseApprox f k * (2 - f * inverseApprox f k)) := by
  simp only [inverseApprox, newtonStep, pow_succ, Nat.mul_comm 2]

theorem inverseApprox_precision (f : K[X]) (hf : f.coeff 0 ≠ 0) (k : ℕ) :
    ReciprocalPrecision (2 ^ k) f (inverseApprox f k) := by
  induction k with
  | zero => simpa only [pow_zero, inverseApprox] using initial_precision f hf
  | succ k ih =>
    simpa only [inverseApprox, pow_succ, Nat.mul_comm 2] using
      newtonStep_precision (2 ^ k) f (inverseApprox f k) ih

theorem inverseApprox_degree (f : K[X]) (k : ℕ) :
    (inverseApprox f k).degree < ((2 ^ k : ℕ) : WithBot ℕ) := by
  cases k with
  | zero =>
    exact lt_of_le_of_lt (degree_C_le : (C (f.coeff 0)⁻¹ : K[X]).degree ≤ 0) (by simp)
  | succ k =>
    simpa only [inverseApprox, pow_succ, Nat.mul_comm 2] using
      newtonStep_degree (2 ^ k) f (inverseApprox f k)

theorem inverseApprox_mod_product (f : K[X]) (hf : f.coeff 0 ≠ 0) (k : ℕ) :
    truncate (2 ^ k) (f * inverseApprox f k) = 1 :=
  precision_mod_product (2 ^ k) f (inverseApprox f k) (pow_pos (by decide) k)
    (inverseApprox_precision f hf k)

theorem monic_reverse_constant (f : K[X]) (hf : f.Monic) : f.reverse.coeff 0 = 1 := by
  rw [coeff_zero_reverse, hf.leadingCoeff]

theorem monic_reverse_initial (f : K[X]) (hf : f.Monic) : inverseApprox f.reverse 0 = 1 := by
  simp only [inverseApprox, monic_reverse_constant f hf, inv_one, map_one]

theorem monic_reverse_precision (f : K[X]) (hf : f.Monic) (k : ℕ) :
    ReciprocalPrecision (2 ^ k) f.reverse (inverseApprox f.reverse k) := by
  apply inverseApprox_precision
  rw [monic_reverse_constant f hf]
  exact one_ne_zero

end NLANewtonReciprocal

end
