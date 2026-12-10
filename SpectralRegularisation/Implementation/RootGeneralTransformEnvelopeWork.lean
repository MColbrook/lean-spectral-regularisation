module

public import SpectralRegularisation.Implementation.FFTClientCauchyWholeLogClockWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork

@[expose] public section

/-! Compare the existing Cauchy and rectangular-product envelopes to the
same rank-dependent scale for one adoption. All order and rank factors
are explicit, including rank zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale
  NLAUniformThinProductRuntime

def adoptionEnvelope (n r : ℕ) : ℝ :=
  logSix n*(n:ℝ)^2*(1+((max 1 r:ℕ):ℝ)^(19/50:ℝ))

theorem area_le_envelope (n r : ℕ) : (n:ℝ)^2 ≤ adoptionEnvelope n r := by
  have lg:=logSix_ge_one n
  have hn:=sq_nonneg (n:ℝ)
  have pp : (0:ℝ)≤((max 1 r:ℕ):ℝ)^(19/50:ℝ):=by positivity
  unfold adoptionEnvelope
  have lc:=mul_le_mul_of_nonneg_right lg hn
  nlinarith only [lc, mul_nonneg (mul_nonneg (by linarith : 0≤logSix n) hn) pp]

theorem cauchy_envelope_bound (n r w cols : ℕ) (hn : 1≤n) (hr : r≤n) (hw : w≤max 1 r)
    (hc : cols≤n) : envelope n w cols ≤ adoptionEnvelope n r := by
  have wr : max 1 w ≤ max 1 r := max_le (le_max_left _ _) hw
  have side : max (max 1 w) cols ≤ n := max_le (wr.trans (max_le hn hr)) hc
  have power : ((max 1 w:ℕ):ℝ)^(19/50:ℝ) ≤ ((max 1 r:ℕ):ℝ)^(19/50:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast wr) (by norm_num)
  have realSide : ((max (max 1 w) cols:ℕ):ℝ) ≤ n := by exact_mod_cast side
  have lg : 0≤logSix n := by have:=logSix_ge_one n;linarith
  unfold envelope adoptionEnvelope
  rw [pow_two,←mul_assoc]
  gcongr

theorem skinny_envelope_bound (n r w : ℕ) (hn : 1≤n) (hw : w≤r+2) {ω : ℝ}
    (h2 : 2<ω) (hex : ω≤119/50) : sizeWeight n w ω ≤ 3*adoptionEnvelope n r := by
  have width : max 1 w ≤ 3*max 1 r := by
    have:=le_max_left 1 r;have:=le_max_right 1 r;omega
  let A : ℝ:=((max 1 r:ℕ):ℝ)
  have a0 : 0≤A := by dsimp only [A];positivity
  have cap : ((max 1 w:ℕ):ℝ) ≤ 3*A := by dsimp only [A];exact_mod_cast width
  have wp : ((max 1 w:ℕ):ℝ)^(ω-2) ≤ ((max 1 w:ℕ):ℝ)^(19/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_left 1 w) (by linarith)
  have wp' : ((max 1 w:ℕ):ℝ)^(19/50:ℝ) ≤ (3*A)^(19/50:ℝ) :=
    Real.rpow_le_rpow (by positivity) cap (by norm_num)
  rw [Real.mul_rpow (by norm_num : 0≤(3:ℝ)) a0] at wp'
  have th : (3:ℝ)^(19/50:ℝ) ≤ 3 := by
    calc
      _ ≤ (3:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have wle:=(wp.trans wp').trans (mul_le_mul_of_nonneg_right th (Real.rpow_nonneg a0 _))
  have lg:=logSix_ge_one n
  have area:=mul_le_mul_of_nonneg_right lg (sq_nonneg (n:ℝ))
  have p0:=Real.rpow_nonneg a0 (19/50:ℝ)
  have sc:=mul_le_mul_of_nonneg_left wle (sq_nonneg (n:ℝ))
  have sc2:=mul_le_mul_of_nonneg_right area p0
  simp only [sizeWeight,Nat.max_eq_right hn,adoptionEnvelope]
  dsimp only [A] at sc sc2 p0
  nlinarith only [sc,sc2,area,sq_nonneg (n:ℝ)]

end NLARootGeneralGenerator
end
