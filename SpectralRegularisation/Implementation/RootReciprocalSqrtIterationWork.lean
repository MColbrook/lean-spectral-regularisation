module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootReciprocalSqrtMathWork

@[expose] public section

/-! Repeated reciprocal-square-root refinement with a squared residual bound.
All statements concern the explicitly defined algebraic iteration. Actual
machine execution and its clock are established in separate modules. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt

def iterate (x y : ℝ) : ℕ → ℝ
  | 0 => y
  | k+1 => reciprocalStep x (iterate x y k)

theorem iterate_invariant (x y : ℝ) (hy : 0 < y)
    (he : 0 ≤ residual x y) (hu : residual x y ≤ 1) (k : ℕ) :
    0 < iterate x y k ∧ 0 ≤ residual x (iterate x y k) ∧
      residual x (iterate x y k) ≤ 1 ∧
      residual x (iterate x y k) ≤ (residual x y)^(2^k) := by
  induction k with
  | zero =>
    simp only [iterate,pow_zero,pow_one]
    exact ⟨hy,he,hu,le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hpos,hlo,hup,hbound⟩
    have hs := step_residual_bounds x (iterate x y k) hlo hup
    have hsq : (residual x (iterate x y k))^2 ≤ residual x (iterate x y k) := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hup hlo
    have hp : 0 ≤ (residual x y)^(2^k) := pow_nonneg he _
    have hpower : (residual x (iterate x y k))^2 ≤
        ((residual x y)^(2^k))^2 := by
      simpa only [pow_two] using mul_le_mul hbound hbound hlo hp
    refine ⟨step_positive x (iterate x y k) hpos hlo,hs.1,
      hs.2.trans (hsq.trans hup),?_⟩
    change residual x (reciprocalStep x (iterate x y k))
      ≤ (residual x y)^(2^(k+1))
    calc
      _ ≤ (residual x (iterate x y k))^2 := hs.2
      _ ≤ ((residual x y)^(2^k))^2 := hpower
      _ = (residual x y)^(2^(k+1)) := by
        rw [←pow_mul,pow_succ (2:ℕ) k]

theorem calibrated_iterate (x d : ℝ) (hd : 0 < d)
    (hupper : x ≤ d^2) (hlower : d^2 ≤ 4*x) (k : ℕ) :
    0 < iterate x d⁻¹ k ∧ 0 ≤ residual x (iterate x d⁻¹ k) ∧
      residual x (iterate x d⁻¹ k) ≤ (3/4:ℝ)^(2^k) := by
  rcases calibrated_residual x d hd hupper hlower with ⟨he,hu⟩
  have hi := iterate_invariant x d⁻¹ (inv_pos.mpr hd) he (by linarith) k
  refine ⟨hi.1,hi.2.1,?_⟩
  calc
    _ ≤ (residual x d⁻¹)^(2^k) := hi.2.2.2
    _ ≤ (3/4:ℝ)^(2^k) := by gcongr

end NLARootReciprocalSqrt
end
