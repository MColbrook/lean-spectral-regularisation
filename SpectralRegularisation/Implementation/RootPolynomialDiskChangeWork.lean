module

public import SpectralRegularisation

@[expose] public section

/-! Exact small-parameter change of a polynomial bounded on the unit circle.
Factor out its zero at the origin and use the already checked polynomial
maximum-modulus bound. This proves the paper's2*M*|t| estimate without an
external numerical or coefficient-bound oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPolynomialDiskChange
open Polynomial NLAPolynomialCircleBounds

theorem unit_disk_change (p : Polynomial ℂ) (M : ℝ)
    (hCircle : ∀ z : ℂ,‖z‖=1 → ‖p.eval z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval z-p.eval 0‖ ≤ 2*M*‖z‖ := by
  have hOrigin : ‖p.eval 0‖ ≤ M := circle_bound_inside p 1 M zero_lt_one hCircle 0 (by simp)
  have hDiv : (X : Polynomial ℂ) ∣ p-C (p.eval 0) := X_dvd_iff.mpr (by
    simp [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨q,hq⟩ := hDiv
  have hEval (w : ℂ) : p.eval w-p.eval 0=w*q.eval w := by
    have h := congrArg (fun f : Polynomial ℂ => f.eval w) hq
    simpa only [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X] using h
  have hQCircle : ∀ w : ℂ,‖w‖=1 → ‖q.eval w‖ ≤ 2*M := by
    intro w hw
    have hNorm := congrArg norm (hEval w)
    rw [norm_mul,hw,one_mul] at hNorm
    calc
      _=‖p.eval w-p.eval 0‖ := hNorm.symm
      _≤‖p.eval w‖+‖p.eval 0‖ := norm_sub_le _ _
      _≤2*M := by linarith only [hCircle w hw,hOrigin]
  have hQ := circle_bound_inside q 1 (2*M) zero_lt_one hQCircle z hz
  rw [hEval,norm_mul]
  exact (mul_le_mul_of_nonneg_left hQ (norm_nonneg z)).trans_eq (by ring)

end NLARootPolynomialDiskChange
end
