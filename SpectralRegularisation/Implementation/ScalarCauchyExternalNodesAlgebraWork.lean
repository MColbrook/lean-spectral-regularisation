module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAScalarCauchyExternalNodes

def point (count j : ℕ) : ℂ := ((4+(j:ℝ)/(count:ℝ):ℝ):ℂ)

theorem point_re (count j : ℕ) : (point count j).re=4+(j:ℝ)/(count:ℝ) := rfl

theorem point_im (count j : ℕ) : (point count j).im=0 := rfl

theorem point_re_ge_four (count j : ℕ) : 4≤(point count j).re := by
  rw [point_re]
  have h : 0≤(j:ℝ)/(count:ℝ):=by positivity
  linarith only [h]

theorem point_injective (count : ℕ) (hCount : 0<count) : Function.Injective (point count) := by
  intro i j hij
  have hRe:=congrArg Complex.re hij
  simp only [point_re] at hRe
  have hdiv : (i:ℝ)/(count:ℝ)=(j:ℝ)/(count:ℝ) := by linarith only [hRe]
  have hN : (count:ℝ)≠0:=by exact_mod_cast (show count≠0 by omega)
  have hmul:=congrArg (fun x : ℝ=>x*(count:ℝ)) hdiv
  simp only [div_mul_cancel₀ _ hN] at hmul
  exact_mod_cast hmul

theorem point_away (count j : ℕ) (z : ℂ) (hz : ‖z‖≤2) : point count j≠z := by
  intro heq
  have hLow:=point_re_ge_four count j
  rw [heq] at hLow
  have hHigh:=Complex.re_le_norm z
  linarith only [hLow,hHigh,hz]

end NLAScalarCauchyExternalNodes
