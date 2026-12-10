module

/- Source shell radii/half-widths, derived squared enclosures, and the
   numerical contraction R<=r/100. All powers and divisions here are analysis. -/
public import SpectralRegularisation.Implementation.ThreeShellGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAThreeShellWidth
open NLAThreeShellGeometry

def squaredMidpoint (a b : ℝ) : ℝ := (a^2+b^2)/2
def squaredHalfWidth (a b : ℝ) : ℝ := (b^2-a^2)/2

theorem squared_enclosure (z c : ℂ) (a b : ℝ) (ha : 0≤a)
    (h : a≤‖z-c‖ ∧ ‖z-c‖≤b) :
    squaredMidpoint a b-squaredHalfWidth a b ≤ squaredDistance z c ∧
      squaredDistance z c ≤ squaredMidpoint a b+squaredHalfWidth a b := by
  rw [squaredDistance_eq_norm]
  dsimp [squaredMidpoint,squaredHalfWidth]
  constructor <;> nlinarith [norm_nonneg (z-c)]

theorem halfWidth_nonneg (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    0≤squaredHalfWidth a b := by unfold squaredHalfWidth;nlinarith

theorem halfWidth_le_relative (a b ε : ℝ) (ha : 0≤a) (hab : a≤b) (hε : 0≤ε)
    (hWidth : b≤(1+ε)*a) : squaredHalfWidth a b ≤ ε*b^2 := by
  have hb : 0≤b := le_trans ha hab
  have hDiff : b-a≤ε*b := by nlinarith
  have hSum : b+a≤2*b := by linarith
  have hProduct := mul_le_mul hDiff hSum (by linarith : 0≤b+a) (mul_nonneg hε hb)
  unfold squaredHalfWidth
  nlinarith only [hProduct]

theorem halfWidth_le_scaled (a b r ε : ℝ) (hr : 0≤r) (ha : 0≤a) (hab : a≤b)
    (hε : 0≤ε) (hWidth : b≤(1+ε)*a) (hb : b≤4*r) :
    squaredHalfWidth a b ≤ 16*ε*r^2 := by
  have hBasic := halfWidth_le_relative a b ε ha hab hε hWidth
  have hb0 : 0≤b := le_trans ha hab
  have hSquare : b^2≤(4*r)^2 := by nlinarith
  have hMul := mul_le_mul_of_nonneg_left hSquare hε
  nlinarith only [hBasic,hMul]

theorem radius_le_hundredth (r ε Δ0 Δ1 Δ2 : ℝ) (hr : 0<r)
    (hε : ε≤1/1600) (h0 : Δ0≤16*ε*r^2) (h1 : Δ1≤16*ε*r^2) (h2 : Δ2≤16*ε*r^2) :
    radius r Δ0 Δ1 Δ2≤r/100 := by
  unfold radius
  apply (div_le_iff₀ (by positivity : 0<4*r)).2
  have hMul := mul_le_mul_of_nonneg_right hε (sq_nonneg r)
  nlinarith only [h0,h1,h2,hMul]

theorem source_width_constant : (1/(2^18:ℝ))≤1/1600 := by norm_num

theorem common_shell_disk (z c : ℂ) (r ε a0 b0 a1 b1 a2 b2 : ℝ)
    (hr : 0<r) (hε : 0≤ε) (hSmall : ε≤1/1600)
    (ha0 : 0≤a0) (ha1 : 0≤a1) (ha2 : 0≤a2)
    (h0 : a0≤‖z-c‖ ∧ ‖z-c‖≤b0)
    (h1 : a1≤‖z-(c+((2*r:ℝ):ℂ))‖ ∧ ‖z-(c+((2*r:ℝ):ℂ))‖≤b1)
    (h2 : a2≤‖z-(c+Complex.I*((2*r:ℝ):ℂ))‖ ∧ ‖z-(c+Complex.I*((2*r:ℝ):ℂ))‖≤b2)
    (hw0 : b0≤(1+ε)*a0) (hw1 : b1≤(1+ε)*a1) (hw2 : b2≤(1+ε)*a2)
    (hb0 : b0≤4*r) (hb1 : b1≤4*r) (hb2 : b2≤4*r) :
    ‖z-centre c r (squaredMidpoint a0 b0) (squaredMidpoint a1 b1) (squaredMidpoint a2 b2)‖≤r/100 := by
  have hDisk := common_point_in_disk z c r (squaredMidpoint a0 b0) (squaredMidpoint a1 b1)
    (squaredMidpoint a2 b2) (squaredHalfWidth a0 b0) (squaredHalfWidth a1 b1)
    (squaredHalfWidth a2 b2) hr (squared_enclosure z c a0 b0 ha0 h0)
    (squared_enclosure z (c+((2*r:ℝ):ℂ)) a1 b1 ha1 h1)
    (squared_enclosure z (c+Complex.I*((2*r:ℝ):ℂ)) a2 b2 ha2 h2)
  apply hDisk.trans
  exact radius_le_hundredth r ε _ _ _ hr hSmall
    (halfWidth_le_scaled a0 b0 r ε hr.le ha0 (h0.1.trans h0.2) hε hw0 hb0)
    (halfWidth_le_scaled a1 b1 r ε hr.le ha1 (h1.1.trans h1.2) hε hw1 hb1)
    (halfWidth_le_scaled a2 b2 r ε hr.le ha2 (h2.1.trans h2.2) hε hw2 hb2)

end NLAThreeShellWidth
end
