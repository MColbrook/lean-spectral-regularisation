module

public import SpectralRegularisation.Implementation.MahlerTropicalBandWork
public import SpectralRegularisation.Implementation.TropicalRadiusComparisonWork
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace NLATropicalRootCertificate

open Polynomial NLAMahlerTropicalBand NLATropicalRadiusComparison
open scoped BigOperators

/-- The actual maximum absolute coefficient after positive radial scaling.
    This is an analytic specification, not an instruction evaluating log/exp. -/
def logCoefficientEnvelope (p : ℂ[X]) (t : ℝ) : ℝ :=
  Real.log ((p.comp (C (Real.exp t : ℂ) * X)).supNorm)

def coefficientLine (p : ℂ[X]) (j : ℕ) (t : ℝ) : ℝ :=
  Real.log ‖p.coeff j‖ + (j : ℝ) * t

theorem coefficientLine_le_envelope (p : ℂ[X]) (j : ℕ) (t : ℝ)
    (hj : p.coeff j ≠ 0) : coefficientLine p j t ≤ logCoefficientEnvelope p t := by
  rw [coefficientLine, ← log_scaled_nonzero_coefficient p t j hj]
  apply Real.log_le_log
  · rw [scaled_coefficient_norm]
    exact mul_pos (norm_pos_iff.mpr hj) (pow_pos (Real.exp_pos t) j)
  · exact Polynomial.le_supNorm _ j

/-- Every nonzero polynomial's logarithmic coefficient envelope is attained
    by a nonzero stored coefficient of index at most its actual degree. -/
theorem exists_maximizing_coefficient (p : ℂ[X]) (hp : p ≠ 0) (t : ℝ) :
    ∃ j : ℕ, p.coeff j ≠ 0 ∧ j ≤ p.natDegree ∧
      logCoefficientEnvelope p t = coefficientLine p j t ∧
      ∀ i, p.coeff i ≠ 0 → coefficientLine p i t ≤ coefficientLine p j t := by
  let q := p.comp (C (Real.exp t : ℂ) * X)
  have hq : q ≠ 0 := by
    intro h
    apply hp
    ext i
    have hi := congrArg (fun a : ℂ[X] => a.coeff i) h
    have he : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero t
    have hi' : p.coeff i * (Real.exp t : ℂ) ^ i = 0 := by
      simpa only [q, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_zero] using hi
    exact (mul_eq_zero.mp hi').resolve_right (pow_ne_zero i he)
  have hS : 0 < q.supNorm := lt_of_le_of_ne q.supNorm_nonneg (by
    intro h
    exact hq (q.supNorm_eq_zero_iff.mp h.symm))
  obtain ⟨j, hj⟩ := q.exists_eq_supNorm
  have hj0 : p.coeff j ≠ 0 := by
    intro h
    have hz : q.coeff j = 0 := by simp [q, Polynomial.comp_C_mul_X_coeff, h]
    rw [hj, hz, norm_zero] at hS
    exact (lt_irrefl 0) hS
  have hAtt : logCoefficientEnvelope p t = coefficientLine p j t := by
    change Real.log q.supNorm = _
    rw [hj]
    exact log_scaled_nonzero_coefficient p t j hj0
  refine ⟨j, hj0, Polynomial.le_natDegree_of_ne_zero hj0, hAtt, ?_⟩
  intro i hi
  rw [← hAtt]
  exact coefficientLine_le_envelope p i t hi

/-- A verified upper-hull hinge certificate implies the desired root-location
    estimate. Producing that certificate by a RAM stack is a separate task.
    Both lists retain multiplicities; zero roots have already been stripped. -/
theorem hull_breaks_approximate_roots {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (x : Fin n → ℝ) (hx : Monotone x)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (a : ℝ)
    (hHull : ∀ t, logCoefficientEnvelope (rootProduct c z) t = a + hingeValue x t) :
    ∀ j, |x j - Real.log ‖z j‖| ≤ Real.log (n + 1 : ℝ) + (n : ℝ) * Real.log 2 := by
  apply sorted_breaks_stable x (fun j => Real.log ‖z j‖) hx hRootOrder a (Real.log ‖c‖)
    (Real.log (n + 1 : ℝ)) ((n : ℝ) * Real.log 2)
  intro t
  rw [← hHull t]
  simpa only [logCoefficientEnvelope, hingeValue] using root_coefficient_log_band c hc z hz t

theorem divided_break_error (x y D N : ℝ) (hN : 0 < N)
    (h : |x - N * y| ≤ D) : |x / N - y| ≤ D / N := by
  have he : x / N - y = (x - N * y) / N := by field_simp
  rw [he, abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).mpr h

theorem exponential_enclosure (x y ε : ℝ) (h : |x-y| ≤ ε) :
    Real.exp x / Real.exp ε ≤ Real.exp y ∧ Real.exp y ≤ Real.exp x * Real.exp ε := by
  have hab := abs_le.mp h
  rw [← Real.exp_sub, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith

theorem log_normSq (z : ℂ) : Real.log (Complex.normSq z) = 2 * Real.log ‖z‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  norm_num

/-- The squared-modulus field comparison has exactly the same orientation as
    the ordinary logarithmic coefficient hull. The common factor two cancels. -/
theorem coefficient_orientation_unsquared_iff (u v w : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (a b : ℕ) :
    ((a+b : ℕ) : ℝ) * Real.log ‖v‖ ≤
        (b : ℝ) * Real.log ‖u‖ + (a : ℝ) * Real.log ‖w‖ ↔
      Complex.normSq v ^ (a+b) ≤ Complex.normSq u ^ b * Complex.normSq w ^ a := by
  rw [← coefficient_orientation_power_iff u v w hu hv hw a b]
  simp only [log_normSq]
  constructor <;> intro h <;> nlinarith

/-- Graeffe's powered roots divide the hull-location error by its exact
    positive integer exponent N. No squarefreeness premise is needed. -/
theorem powered_hull_log_error {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (N : ℕ) (hN : 0 < N)
    (x : Fin n → ℝ) (hx : Monotone x)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (a : ℝ)
    (hHull : ∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j ^ N)) t =
      a + hingeValue x t) :
    ∀ j, |x j / (N : ℝ) - Real.log ‖z j‖| ≤
      (Real.log (n+1 : ℝ) + (n : ℝ)*Real.log 2) / (N : ℝ) := by
  have hPowers : Monotone (fun j => Real.log ‖z j ^ N‖) := by
    intro i j hij
    simp only [norm_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (hRootOrder hij) (Nat.cast_nonneg N)
  have h := hull_breaks_approximate_roots c hc (fun j => z j ^ N)
    (fun j => pow_ne_zero N (hz j)) x hx hPowers a hHull
  intro j
  apply divided_break_error _ _ _ _ (by exact_mod_cast hN)
  simpa only [norm_pow, Real.log_pow] using h j

theorem powered_hull_relative_enclosure {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (N : ℕ) (hN : 0 < N)
    (x : Fin n → ℝ) (hx : Monotone x)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (a : ℝ)
    (hHull : ∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j ^ N)) t =
      a + hingeValue x t) (j : Fin n) :
    Real.exp (x j / (N : ℝ)) /
        Real.exp ((Real.log (n+1 : ℝ)+(n : ℝ)*Real.log 2)/(N : ℝ)) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (x j / (N : ℝ)) *
        Real.exp ((Real.log (n+1 : ℝ)+(n : ℝ)*Real.log 2)/(N : ℝ)) := by
  have h := exponential_enclosure _ _ _
    (powered_hull_log_error c hc z hz N hN x hx hRootOrder a hHull j)
  simpa only [Real.exp_log (norm_pos_iff.mpr (hz j))] using h

/-- The source edge formula uses norm squares and exponent 1/(2*k*N),
    exactly matching exp of the ordinary hull break divided by N. -/
theorem edge_radius_formula (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    (Complex.normSq u / Complex.normSq v) ^ (1 / (2 * (k : ℝ) * (N : ℝ))) =
      Real.exp ((Real.log ‖u‖ - Real.log ‖v‖) / (k : ℝ) / (N : ℝ)) := by
  have huS := Complex.normSq_pos.mpr hu
  have hvS := Complex.normSq_pos.mpr hv
  rw [Real.rpow_def_of_pos (div_pos huS hvS), Real.log_div huS.ne' hvS.ne',
    log_normSq, log_normSq]
  congr 1
  field_simp
  <;> ring

end NLATropicalRootCertificate

end
