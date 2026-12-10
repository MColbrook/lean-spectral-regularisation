module

public import SpectralRegularisation.Implementation.CoefficientHullWork
public import SpectralRegularisation.Implementation.RootRadiusNumericsWork

@[expose] public section

noncomputable section

namespace NLACoefficientRootRadius

open Polynomial NLAMahlerTropicalBand NLATropicalRadiusComparison
open NLATropicalRootCertificate NLACoefficientHull NLARootRadiusNumerics
open scoped BigOperators

def hullWidth (n : ℕ) : ℝ := Real.log (n+1 : ℝ) + (n : ℝ)*Real.log 2

theorem rootProduct_constant_ne_zero {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) : (rootProduct c z).coeff 0 ≠ 0 := by
  have he : (rootProduct c z).eval 0 = c * ∏ j, -z j := by
    simp [rootProduct,Polynomial.eval_prod]
  rw [Polynomial.coeff_zero_eq_eval_zero,he]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr (fun j _ => neg_ne_zero.mpr (hz j)))

theorem rootProduct_natDegree {n : ℕ} (c : ℂ) (hc : c ≠ 0) (z : Fin n → ℂ) :
    (rootProduct c z).natDegree = n := by
  simpa using natDegree_scaled_rootProduct c hc z 1 (by norm_num)

/-- The coefficient scan constructs the graph certificate used in the root
    comparison; it is not an input hypothesis of this result. -/
theorem computed_hull_log_certificate {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) :
    ∃ a : ℝ, ∃ x : Fin n → ℝ, Monotone x ∧
      (∀ t, logCoefficientEnvelope (rootProduct c z) t = a + hingeValue x t) ∧
      ∀ j, |x j - Real.log ‖z j‖| ≤ hullWidth n := by
  have hCert := coefficientHull_certificate (rootProduct c z) (rootProduct_constant_ne_zero c hc z hz)
  rw [rootProduct_natDegree c hc z] at hCert
  obtain ⟨a,x,hx,hHull⟩ := hCert
  exact ⟨a,x,hx,hHull,hull_breaks_approximate_roots c hc z hz x hx hRootOrder a hHull⟩

theorem hullWidth_monotone : Monotone hullWidth := by
  intro n m hnm
  have hCast : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hLog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)+1)
    (show (n : ℝ)+1 ≤ (m : ℝ)+1 by linarith)
  have hMul := mul_le_mul_of_nonneg_right hCast (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold hullWidth
  linarith

theorem hullWidth_div_le_rho_quarter {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) : hullWidth n / (N : ℝ) ≤ relativeRadiusError m / 4 := by
  have hPos : (0 : ℝ) < N := by
    have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast hn
  have hW : hullWidth n ≤ 2*(m : ℝ)*Real.log 2 := by
    apply (hullWidth_monotone hnm).trans
    simpa only [hullWidth,add_comm] using logarithmic_width_bound m
  exact (div_le_div_of_nonneg_right hW hPos.le).trans (graeffe_log_error_bound hm hN)

theorem hull_radius_multiplier {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) : Real.exp (hullWidth n / (N : ℝ)) < 1+relativeRadiusError m := by
  have hPos : (0 : ℝ) < N := by
    have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast hn
  have hLe := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hullWidth_monotone hnm) hPos.le)
  apply hLe.trans_lt
  simpa only [hullWidth,add_comm] using graeffe_radius_multiplier hm hN

/-- All root multiplicities are retained under powering. The full exact hull
    certificate is derived from coefficients, with log error divided by N. -/
theorem computed_powered_hull_certificate {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (N : ℕ) (hN : 0 < N)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) :
    ∃ a : ℝ, ∃ x : Fin n → ℝ, Monotone x ∧
      (∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j ^ N)) t = a + hingeValue x t) ∧
      ∀ j, |x j / (N : ℝ) - Real.log ‖z j‖| ≤ hullWidth n / (N : ℝ) := by
  have hCert := coefficientHull_certificate (rootProduct c (fun j => z j ^ N))
    (rootProduct_constant_ne_zero c hc _ (fun j => pow_ne_zero N (hz j)))
  rw [rootProduct_natDegree c hc (fun j => z j ^ N)] at hCert
  obtain ⟨a,x,hx,hHull⟩ := hCert
  exact ⟨a,x,hx,hHull,powered_hull_log_error c hc z hz N hN x hx hRootOrder a hHull⟩

/-- Source numerical constants applied to the actual computed hull. The
    exponential values specify implicit edge estimates only; a field-only
    bracketing program and returned endpoint arrays are still separate. -/
theorem computed_hull_relative_radii {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) :
    ∃ a : ℝ, ∃ x : Fin n → ℝ, Monotone x ∧
      (∀ t, logCoefficientEnvelope (rootProduct c (fun j => z j ^ N)) t = a + hingeValue x t) ∧
      Monotone (fun j => Real.exp (x j / (N : ℝ))) ∧
      ∀ j, Real.exp (x j / (N : ℝ)) / (1+relativeRadiusError m) ≤ ‖z j‖ ∧
        ‖z j‖ ≤ Real.exp (x j / (N : ℝ)) * (1+relativeRadiusError m) := by
  have hNat : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hPos : (0 : ℝ) < N := by exact_mod_cast hNat
  obtain ⟨a,x,hx,hHull,hError⟩ := computed_powered_hull_certificate c hc z hz N hNat hRootOrder
  have hMultiplier := hull_radius_multiplier hnm hm hN
  refine ⟨a,x,hx,hHull,?_,?_⟩
  · intro i j hij
    exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hPos).mpr (hx hij))
  · intro j
    have h := powered_hull_relative_enclosure c hc z hz N hNat x hx hRootOrder a hHull j
    change Real.exp (x j / (N : ℝ)) / Real.exp (hullWidth n / (N : ℝ)) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ Real.exp (x j / (N : ℝ)) * Real.exp (hullWidth n / (N : ℝ)) at h
    constructor
    · exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hMultiplier.le).trans h.1
    · exact h.2.trans (mul_le_mul_of_nonneg_left hMultiplier.le (Real.exp_pos _).le)

end NLACoefficientRootRadius

end
