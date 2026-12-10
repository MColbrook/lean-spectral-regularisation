module

/- Squared-distance geometry for the three-shell annulus search. These are
   geometric lemmas; execution of a shell-search controller is separate. -/
public import SpectralRegularisation
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAThreeShellGeometry

def squaredDistance (z c : ℂ) : ℝ := (z.re-c.re)^2+(z.im-c.im)^2
def centre (c : ℂ) (r R0 R1 R2 : ℝ) : ℂ := c+
  (((4*r^2+R0-R1)/(4*r):ℝ):ℂ)+Complex.I*(((4*r^2+R0-R2)/(4*r):ℝ):ℂ)
def radius (r Δ0 Δ1 Δ2 : ℝ) : ℝ := (2*Δ0+Δ1+Δ2)/(4*r)

theorem squaredDistance_eq_norm (z c : ℂ) : squaredDistance z c=‖z-c‖^2 := by
  rw [Complex.sq_norm]
  simp [squaredDistance,Complex.normSq_apply,pow_two]

theorem real_offset_difference (z c : ℂ) (r : ℝ) :
    squaredDistance z c-squaredDistance z (c+((2*r:ℝ):ℂ))=4*r*(z.re-c.re)-4*r^2 := by
  simp [squaredDistance]
  ring

theorem imaginary_offset_difference (z c : ℂ) (r : ℝ) :
    squaredDistance z c-squaredDistance z (c+Complex.I*((2*r:ℝ):ℂ))=4*r*(z.im-c.im)-4*r^2 := by
  simp [squaredDistance]
  ring

theorem real_coordinate_error (z c : ℂ) (r R0 R1 R2 Δ0 Δ1 : ℝ) (hr : 0<r)
    (h0 : R0-Δ0 ≤ squaredDistance z c ∧ squaredDistance z c ≤ R0+Δ0)
    (h1 : R1-Δ1 ≤ squaredDistance z (c+((2*r:ℝ):ℂ)) ∧
      squaredDistance z (c+((2*r:ℝ):ℂ)) ≤ R1+Δ1) :
    |(z-centre c r R0 R1 R2).re| ≤ (Δ0+Δ1)/(4*r) := by
  have hDiff := real_offset_difference z c r
  have hr4 : 0<4*r := by positivity
  have hCoord : (z-centre c r R0 R1 R2).re=z.re-c.re-(4*r^2+R0-R1)/(4*r) := by
    simp only [centre,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hCancel : (4*r)*((4*r^2+R0-R1)/(4*r))=4*r^2+R0-R1 :=
    mul_div_cancel₀ _ (ne_of_gt hr4)
  rw [hCoord,abs_le]
  constructor
  · have hLower : -(Δ0+Δ1) ≤ (z.re-c.re-(4*r^2+R0-R1)/(4*r))*(4*r) := by
      nlinarith [h0.1,h0.2,h1.1,h1.2]
    simpa only [neg_div] using (div_le_iff₀ hr4).2 hLower
  · apply (le_div_iff₀ hr4).2
    nlinarith [h0.1,h0.2,h1.1,h1.2]

theorem imaginary_coordinate_error (z c : ℂ) (r R0 R1 R2 Δ0 Δ2 : ℝ) (hr : 0<r)
    (h0 : R0-Δ0 ≤ squaredDistance z c ∧ squaredDistance z c ≤ R0+Δ0)
    (h2 : R2-Δ2 ≤ squaredDistance z (c+Complex.I*((2*r:ℝ):ℂ)) ∧
      squaredDistance z (c+Complex.I*((2*r:ℝ):ℂ)) ≤ R2+Δ2) :
    |(z-centre c r R0 R1 R2).im| ≤ (Δ0+Δ2)/(4*r) := by
  have hDiff := imaginary_offset_difference z c r
  have hr4 : 0<4*r := by positivity
  have hCoord : (z-centre c r R0 R1 R2).im=z.im-c.im-(4*r^2+R0-R2)/(4*r) := by
    simp only [centre,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hCancel : (4*r)*((4*r^2+R0-R2)/(4*r))=4*r^2+R0-R2 :=
    mul_div_cancel₀ _ (ne_of_gt hr4)
  rw [hCoord,abs_le]
  constructor
  · have hLower : -(Δ0+Δ2) ≤ (z.im-c.im-(4*r^2+R0-R2)/(4*r))*(4*r) := by
      nlinarith [h0.1,h0.2,h2.1,h2.2]
    simpa only [neg_div] using (div_le_iff₀ hr4).2 hLower
  · apply (le_div_iff₀ hr4).2
    nlinarith [h0.1,h0.2,h2.1,h2.2]

theorem common_point_in_disk (z c : ℂ) (r R0 R1 R2 Δ0 Δ1 Δ2 : ℝ) (hr : 0<r)
    (h0 : R0-Δ0 ≤ squaredDistance z c ∧ squaredDistance z c ≤ R0+Δ0)
    (h1 : R1-Δ1 ≤ squaredDistance z (c+((2*r:ℝ):ℂ)) ∧
      squaredDistance z (c+((2*r:ℝ):ℂ)) ≤ R1+Δ1)
    (h2 : R2-Δ2 ≤ squaredDistance z (c+Complex.I*((2*r:ℝ):ℂ)) ∧
      squaredDistance z (c+Complex.I*((2*r:ℝ):ℂ)) ≤ R2+Δ2) :
    ‖z-centre c r R0 R1 R2‖ ≤ radius r Δ0 Δ1 Δ2 := by
  have hRe := real_coordinate_error z c r R0 R1 R2 Δ0 Δ1 hr h0 h1
  have hIm := imaginary_coordinate_error z c r R0 R1 R2 Δ0 Δ2 hr h0 h2
  calc
    _ ≤ |(z-centre c r R0 R1 R2).re|+|(z-centre c r R0 R1 R2).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (Δ0+Δ1)/(4*r)+(Δ0+Δ2)/(4*r) := add_le_add hRe hIm
    _ = _ := by unfold radius;ring

end NLAThreeShellGeometry
end
