module

public import SpectralRegularisation.Implementation.DerivativeLocalCaptureUnitWork
public import SpectralRegularisation.Implementation.DerivativeLocalZeroRadiusWork
public import SpectralRegularisation.Implementation.DerivativeAffineTransportWork
public import SpectralRegularisation.Implementation.DerivativeAffineNormalizationWork
public import Mathlib.Tactic

@[expose] public section

/-! AI exact local2d derivative capture for every closed disk, including
radius zero. Selected factors divide the actual input polynomial. -/
noncomputable section
namespace NLADerivativeLocalCaptureDisk
open scoped BigOperators
open NLADerivativeLocalCaptureUnit NLADerivativeLocalZeroRadius
  NLADerivativeAffineTransport NLADerivativeAffineNormalization

theorem disk_capture_of_selected_divisibility (l d : ℕ) (hd : 0 < d)
    (p : Polynomial ℂ) (hp : p≠0) (a : Fin (l+1) → ℂ)
    (hDvd : (∏ i, (Polynomial.X-Polynomial.C (a i))) ∣ p)
    (hDegree : p.natDegree=l+d) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ i, ‖a i-c‖ ≤ R) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧ ‖z-c‖ ≤ 2*(d:ℝ)*R := by
  by_cases hzero : R=0
  · obtain ⟨s,hs⟩ := hDvd
    refine ⟨c,root_iterate_of_zero_radius_factors p s l a c hs (by simpa only [hzero] using ha),?_⟩
    simp [hzero]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
    let r : ℂ := (R:ℂ)
    have hr : r≠0 := by
      dsimp [r]
      exact_mod_cast hzero
    let q : Polynomial ℂ := p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X)
    let b : Fin (l+1) → ℂ := fun i => (a i-c)/r
    have hq : q≠0 := affine_comp_ne_zero p hp r c hr
    have hqDegree : q.natDegree=l+d := (affine_comp_natDegree p r c hr).trans hDegree
    have hDvdB : (∏ i, (Polynomial.X-Polynomial.C (b i))) ∣ q :=
      normalized_selected_factors_dvd p l a r c hr hDvd
    have hb : ∀ i, ‖b i‖ ≤ 1 := fun i => normalized_root_norm_le_one (a i) c R hRpos (ha i)
    obtain ⟨z,hz,hznorm⟩ := unit_disk_capture_of_selected_divisibility l d hd q hq b hDvdB hqDegree hb
    refine ⟨c+r*z,derivative_root_transport p r c z l hr hz,?_⟩
    have hrnorm : ‖r‖=R := by simp [r,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRpos]
    calc
      ‖(c+r*z)-c‖=R*‖z‖ := by
        have heq : (c+r*z)-c=r*z := by ring
        rw [heq,norm_mul,hrnorm]
      _ ≤ R*(2*(d:ℝ)) := mul_le_mul_of_nonneg_left hznorm hR
      _ = 2*(d:ℝ)*R := by ring

end NLADerivativeLocalCaptureDisk
end
