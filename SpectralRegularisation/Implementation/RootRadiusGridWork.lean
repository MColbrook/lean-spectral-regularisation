module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootRadiusNumericsWork
public import SpectralRegularisation.Implementation.PositiveRootBisectionWork

@[expose] public section

noncomputable section

namespace NLARootRadiusGrid

open NLARootRadiusNumerics NLAPositiveRootBisection

def gridDepth (m : ℕ) : ℕ := Nat.clog 2 (2^37*m^2)

theorem grid_inverse_power_bound (m : ℕ) (hm : 2 ≤ m) :
    1/(2 : ℝ)^(gridDepth m) ≤ relativeRadiusError m / 4 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hNat : 2^37*m^2 ≤ 2^(gridDepth m) := Nat.le_pow_clog (by decide) _
  have hReal : (2 : ℝ)^37*(m : ℝ)^2 ≤ (2 : ℝ)^(gridDepth m) := by exact_mod_cast hNat
  have hρ := relative_error_positive_small hm
  have hId : (relativeRadiusError m/4)*((2 : ℝ)^37*(m : ℝ)^2) = 1 := by
    unfold relativeRadiusError
    field_simp
    <;> ring
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  have hMul := mul_le_mul_of_nonneg_left hReal (by linarith [hρ.1] : 0 ≤ relativeRadiusError m/4)
  simpa only [hId] using hMul

theorem grid_bisection_relative_width (m : ℕ) (hm : 2 ≤ m) (q u : ℝ) (hu : 0 ≤ u) :
    (bisectPoint q (gridDepth m) (u/2) u).2 ≤
      (1+relativeRadiusError m/4)*(bisectPoint q (gridDepth m) (u/2) u).1 := by
  have hρ := relative_error_positive_small hm
  have h := dyadic_bisection_relative_width q (gridDepth m) (u/2) (relativeRadiusError m/4)
    (by positivity) (by linarith [hρ.1]) (grid_inverse_power_bound m hm)
  simpa only [show 2*(u/2) = u by ring] using h

theorem paper_coarse_depth_bound (B : ℕ) : Nat.clog 2 (B+9) ≤ 3+Nat.clog 2 (B+2) := by
  apply NLANaturalCeilLog.clog_le_of_le_power
  have hB : B+2 ≤ 2^(Nat.clog 2 (B+2)) := Nat.le_pow_clog (by decide) _
  rw [pow_add]
  norm_num
  omega

theorem edge_exponent_bound (m k N : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (hN : N < 2^39*m^3) : 2*k*N+1 ≤ 2^40*m^4 := by
  have hStrict : 2*k*N < 2^40*m^4 := by
    calc
      2*k*N ≤ 2*m*N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 hk)
      _ < 2*m*(2^39*m^3) := Nat.mul_lt_mul_of_pos_left hN (by omega)
      _ = 2^40*m^4 := by ring
  omega

theorem edge_power_depth_bound (m k N : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (hN : N < 2^39*m^3) : Nat.clog 2 (2*k*N+1) ≤ 40+4*Nat.clog 2 m := by
  apply NLANaturalCeilLog.clog_le_of_le_power
  have hmPow : m ≤ 2^(Nat.clog 2 m) := Nat.le_pow_clog (by decide) _
  calc
    2*k*N+1 ≤ 2^40*m^4 := edge_exponent_bound m k N hm hk hN
    _ ≤ 2^40*(2^(Nat.clog 2 m))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmPow 4)
    _ = 2^(40+4*Nat.clog 2 m) := by
      simp only [pow_add,Nat.mul_comm 4 (Nat.clog 2 m),pow_mul]

theorem enlarged_grid_ratio (m : ℕ) (hm : 2 ≤ m) (l u : ℝ) (hl : 0 < l)
    (hWidth : u ≤ (1+relativeRadiusError m/4)*l) :
    (u*(1+relativeRadiusError m))/(l/(1+relativeRadiusError m)) ≤ 1+4*relativeRadiusError m := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  have hEnlarge := enlarged_relative_width l u (1+relativeRadiusError m) (relativeRadiusError m/4) hβ hWidth
  have hMargin := mul_le_mul_of_nonneg_right (enclosure_width_margin hm) (div_pos hl hβ).le
  exact (div_le_iff₀ (div_pos hl hβ)).mpr (hEnlarge.trans hMargin)

/-- The upper search bound is discharged for the implicit estimate, not just
    for the true radius. The source gives true radius at most17. -/
theorem implicit_estimate_upper_bound (m : ℕ) (hm : 2 ≤ m) (q r : ℝ)
    (hr : r ≤ 17) (hLower : q/(1+relativeRadiusError m) ≤ r) : q < 64 := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  have hq : q ≤ r*(1+relativeRadiusError m) := (div_le_iff₀ hβ).mp hLower
  have hProd := mul_le_mul_of_nonneg_right hr hβ.le
  nlinarith [hρ.2]

theorem translated_radius_upper_bound (z C : ℂ) (hz : ‖z‖ ≤ 1) (hC : ‖C‖ ≤ 16) :
    ‖z-C‖ ≤ 17 := (norm_sub_le z C).trans (by linarith)

theorem paper_threshold_positive (B : ℕ) : 0 < (1/2 : ℝ)^B / 8 := by positivity

end NLARootRadiusGrid

end
