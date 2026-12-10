module

public import SpectralRegularisation.Implementation.RootQuotientFFTComplexityWork

@[expose] public section

/-! Raw capacity recurrence normalized without dropping the transform volume.
The recurrence remains a premise for a future physical FFT execution proof. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTRawComplexity
open NLARootQuotientFFTComplexity

theorem transform_capacity_identity_real (h : ℕ) :
    (2:ℝ)^(h/2+1)*2^((h+1)/2+1)=4*2^h := by
  exact_mod_cast transform_capacity_identity h

theorem normalized_step_from_raw (T : ℕ→ℝ) (C : ℝ) (h : ℕ)
    (hStep : T h≤(2:ℝ)^(h/2+1)*T ((h+1)/2+1)+C*(2:ℝ)^h*((h+1:ℕ):ℝ)) :
    T h/(2:ℝ)^h≤4*(T ((h+1)/2+1)/(2:ℝ)^((h+1)/2+1))+C*((h+1:ℕ):ℝ) := by
  have hp : (2:ℝ)^h≠0 := by positivity
  have hq : (2:ℝ)^((h+1)/2+1)≠0 := by positivity
  have hc : (2:ℝ)^(h/2+1)/(2:ℝ)^h=4/(2:ℝ)^((h+1)/2+1) := by
    apply (div_eq_div_iff hp hq).mpr
    exact transform_capacity_identity_real h
  calc
    _ ≤ ((2:ℝ)^(h/2+1)*T ((h+1)/2+1)+C*(2:ℝ)^h*((h+1:ℕ):ℝ))/(2:ℝ)^h :=
      div_le_div_of_nonneg_right hStep (by positivity)
    _ = ((2:ℝ)^(h/2+1)/(2:ℝ)^h)*T ((h+1)/2+1)+C*((h+1:ℕ):ℝ) := by
      field_simp
    _ = _ := by rw [hc]; ring

theorem capacity_log_cube_bound (T : ℕ→ℝ) (C A : ℝ)
    (hC : 0≤C) (hCA : C≤A)
    (hBase : ∀ h : ℕ,h≤5 → T h≤A*(2:ℝ)^h*((max 1 (h-2):ℕ):ℝ)^3)
    (hStep : ∀ h : ℕ,6≤h →
      T h≤(2:ℝ)^(h/2+1)*T ((h+1)/2+1)+C*(2:ℝ)^h*((h+1:ℕ):ℝ))
    (h : ℕ) : T h≤A*(2:ℝ)^h*((h+1:ℕ):ℝ)^3 := by
  have hb (j : ℕ) (hj : j≤5) : T j/(2:ℝ)^j≤A*((max 1 (j-2):ℕ):ℝ)^3 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mpr
    convert hBase j hj using 1 <;> ring
  have hs (j : ℕ) (hj : 6≤j) := normalized_step_from_raw T C j (hStep j hj)
  have hh:=normalized_log_cube_bound (fun j => T j/(2:ℝ)^j) C A hC hCA hb hs h
  have hd := (div_le_iff₀ (by positivity : (0:ℝ)<2^h)).mp hh
  calc
    T h ≤ (A*((h+1:ℕ):ℝ)^3)*(2:ℝ)^h := hd
    _ = _ := by ring

end NLARootQuotientFFTRawComplexity
end
