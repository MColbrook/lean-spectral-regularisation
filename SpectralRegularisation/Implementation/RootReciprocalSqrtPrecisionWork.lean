module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootReciprocalSqrtMathWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtIterationWork

@[expose] public section

/-! A kernel-checked precision bound. Reuses Mathlib's power monotonicity and
antitonicity on [0,1]; no numerical native execution is used. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt

theorem calibrated_precision (x d : ℝ) (hd : 0 < d)
    (hupper : x ≤ d^2) (hlower : d^2 ≤ 4*x) (bits k : ℕ)
    (hcount : 4*bits ≤ 2^k) :
    0 ≤ residual x (iterate x d⁻¹ k) ∧
      residual x (iterate x d⁻¹ k) ≤ (1/2:ℝ)^bits := by
  have hi := calibrated_iterate x d hd hupper hlower k
  refine ⟨hi.2.1,?_⟩
  calc
    _ ≤ (3/4:ℝ)^(2^k) := hi.2.2
    _ ≤ (3/4:ℝ)^(4*bits) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount
    _ = ((3/4:ℝ)^4)^bits := by rw [pow_mul]
    _ ≤ (1/2:ℝ)^bits := pow_le_pow_left₀ (by norm_num) (by norm_num) _

end NLARootReciprocalSqrt
end
