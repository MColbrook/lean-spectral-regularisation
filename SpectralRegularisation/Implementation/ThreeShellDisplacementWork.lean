module

/- Consequences of the actual common-point disk for the source annulus search. -/
public import SpectralRegularisation.Implementation.ThreeShellWidthWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAThreeShellDisplacement

theorem real_offset_norm (z c : ℂ) (r : ℝ) (hr : 0≤r) (h : ‖z-c‖≤r) :
    ‖z-(c+((2*r:ℝ):ℂ))‖≤3*r := by
  have hEq : z-(c+((2*r:ℝ):ℂ))=(z-c)-((2*r:ℝ):ℂ) := by ring
  rw [hEq]
  have hNorm : ‖((2*r:ℝ):ℂ)‖=2*r := by simp [abs_of_nonneg hr]
  have hTriangle := norm_sub_le (z-c) (((2*r:ℝ):ℂ))
  rw [hNorm] at hTriangle
  linarith

theorem imaginary_offset_norm (z c : ℂ) (r : ℝ) (hr : 0≤r) (h : ‖z-c‖≤r) :
    ‖z-(c+Complex.I*((2*r:ℝ):ℂ))‖≤3*r := by
  have hEq : z-(c+Complex.I*((2*r:ℝ):ℂ))=(z-c)-Complex.I*((2*r:ℝ):ℂ) := by ring
  rw [hEq]
  have hNorm : ‖Complex.I*((2*r:ℝ):ℂ)‖=2*r := by simp [norm_mul,abs_of_nonneg hr]
  have hTriangle := norm_sub_le (z-c) (Complex.I*((2*r:ℝ):ℂ))
  rw [hNorm] at hTriangle
  linarith

theorem upper_endpoint_le_four (a b distance r ε : ℝ) (hr : 0≤r)
    (ha : 0≤a) (hA : a≤distance) (hDistance : distance≤3*r)
    (hWidth : b≤(1+ε)*a) (hε : ε≤1/3) : b≤4*r := by
  have hMul := mul_le_mul_of_nonneg_right hε ha
  nlinarith only [hA,hDistance,hWidth,hMul]

theorem centre_displacement (z c Y : ℂ) (r a ε : ℝ) (hr : 0<r) (ha : 0≤a)
    (hRoot : a≤‖z-c‖ ∧ ‖z-c‖≤r) (hWidth : r≤(1+ε)*a)
    (hε : ε≤1/1600) (hDisk : ‖z-Y‖≤r/100) :
    r/2≤‖Y-c‖ ∧ ‖Y-c‖≤2*r := by
  have hMul := mul_le_mul_of_nonneg_right hε ha
  have hLower : 3*r/4≤‖z-c‖ := by nlinarith only [hMul,hWidth,hRoot.1,hRoot.2]
  have hFirst := norm_add_le (z-Y) (Y-c)
  have hFirstEq : (z-Y)+(Y-c)=z-c := by ring
  rw [hFirstEq] at hFirst
  have hSecond := norm_add_le (Y-z) (z-c)
  have hSecondEq : (Y-z)+(z-c)=Y-c := by ring
  rw [hSecondEq,norm_sub_rev Y z] at hSecond
  constructor <;> linarith

theorem centre_norm_from_unit_root (z Y : ℂ) (r : ℝ) (hz : ‖z‖≤1) (hDisk : ‖z-Y‖≤r/100) :
    ‖Y‖≤1+r/100 := by
  have hTriangle := norm_add_le (Y-z) z
  have hEq : (Y-z)+z=Y := by ring
  rw [hEq,norm_sub_rev Y z] at hTriangle
  linarith

theorem small_degree_contradiction (c Y : ℂ) (r : ℝ) (hr : 0<r)
    (hMove : r/2≤‖Y-c‖) (hInside : ‖c-Y‖≤r/100) : False := by
  rw [norm_sub_rev c Y] at hInside
  linarith

end NLAThreeShellDisplacement
end
