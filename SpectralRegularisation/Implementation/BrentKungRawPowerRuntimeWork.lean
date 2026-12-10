module

public import SpectralRegularisation.Implementation.BrentKungRawPowerExecutionWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerRuntime
open NLABrentKungRawPowerSuffix NLAPolynomialClientRuntime

def rawClock (radix NW NV e : ℕ) : ℕ := 42*NW+55+suffixClock radix NV e

def clockConstant (a : ℕ) : ℝ :=
 divisionConstant a+NLABrentKungModularPowerRuntime.clockConstant a+200

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
 have hD := divisionConstant_positive a
 have hP := NLABrentKungModularPowerRuntime.clockConstant_positive a
 dsimp [clockConstant]
 linarith

set_option maxRecDepth 8192 in
theorem rawClock_bound (a NW NV e : ℕ) (ha : 0<a) (hCount : e+1≤NW) :
 (rawClock (2^a) NW NV e : ℝ)≤clockConstant a*
   ((Nat.clog 2 (NW+NV+2):ℝ)+2)^2*((NW+NV+2:ℕ):ℝ)^exponent a := by
 let U : ℕ := NW+NV+2
 let H : ℝ := (Nat.clog 2 U:ℝ)+2
 let V : ℝ := (U:ℝ)^exponent a
 let D : ℝ := divisionConstant a
 let P : ℝ := NLABrentKungModularPowerRuntime.clockConstant a
 have hU : 0<U := by dsimp [U];omega
 have hH : 1≤H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
 have hH0 : 0≤H := by linarith
 have hHsq : 1≤H^2 := by nlinarith only [hH]
 have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast hU : (1:ℝ)≤U)
   ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
 have hV0 : 0≤V := by linarith
 have hSize : (U:ℝ)≤V := natural_le_power a U (by omega)
 have hNW : (NW:ℝ)≤V := by
   have h : (NW:ℝ)≤U := by exact_mod_cast (show NW≤U by dsimp [U];omega)
   exact h.trans hSize
 have heV : (e:ℝ)≤V := by
   have h : (e:ℝ)≤U := by exact_mod_cast (show e≤U by dsimp [U];omega)
   exact h.trans hSize
 have hD : 0<D := divisionConstant_positive a
 have hP : 0<P := NLABrentKungModularPowerRuntime.clockConstant_positive a
 have hScale : V≤H^2*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hHsq hV0
 change _≤(D+P+200)*H^2*V
 by_cases he : e=0
 · have hClock : (rawClock (2^a) NW NV e:ℝ)=42*(NW:ℝ)+63 := by
     simp only [rawClock,suffixClock,he,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
     ring
   rw [hClock]
   have hPositive : 0<D+P := by linarith
   have hExtra : 0≤(D+P)*(H^2*V) := mul_nonneg hPositive.le (by positivity)
   nlinarith only [hNW,hV,hScale,hExtra]
 · have hk : 2≤(2:ℕ)^a := by
     have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
     simpa only [pow_one] using h
   have hDivNat := NLAPolynomialRemainderUniformClock.divisionClock_le_uniform (2^a) NV (e+1) e U hk
     (by dsimp [U];omega) (by dsimp [U];omega) le_rfl
   have hLog : (Nat.clog 2 U:ℝ)+1≤H^2 := by dsimp [H] at *;nlinarith [Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ)]
   have hDiv : (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) NV (e+1) e:ℝ)≤D*H^2*V := by
     calc
       _≤(NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^a) U:ℝ) := by exact_mod_cast hDivNat
       _≤D*((Nat.clog 2 U:ℝ)+1)*V := uniformDivisionClock_le a U ha hU
       _≤D*H^2*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hD.le) hV0
   have hLogNat : Nat.clog 2 (e+2)≤Nat.clog 2 U :=
     Nat.clog_le_of_le_pow ((show e+2≤U by dsimp [U];omega).trans (Nat.le_pow_clog (by decide : 1<2) U))
   have hSmallH : (Nat.clog 2 (e+2):ℝ)+2≤H := by
     dsimp [H]
     exact_mod_cast Nat.add_le_add_right hLogNat 2
   have hSmallH0 : 0≤(Nat.clog 2 (e+2):ℝ)+2 := by positivity
   have hSquare : ((Nat.clog 2 (e+2):ℝ)+2)^2≤H^2 := by nlinarith only [hSmallH,hSmallH0,hH0]
   have hPower : (e:ℝ)^exponent a≤V := Real.rpow_le_rpow (Nat.cast_nonneg e)
     (by exact_mod_cast (show e≤U by dsimp [U];omega)) ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
   have hPowerClock : (NLABrentKungModularPowerClock.powerClock (2^a) e (e+1):ℝ)≤P*H^2*V := by
     apply (NLABrentKungModularPowerRuntime.powerClock_bound a e (e+1) ha (Nat.pos_of_ne_zero he) le_rfl).trans
     exact mul_le_mul (mul_le_mul_of_nonneg_left hSquare hP.le) hPower (by positivity) (by positivity)
   have hClock : (rawClock (2^a) NW NV e:ℝ)=42*(NW:ℝ)+55+
     (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) NV (e+1) e:ℝ)+19*(e:ℝ)+
     (NLABrentKungModularPowerClock.powerClock (2^a) e (e+1):ℝ)+75 := by
     simp only [rawClock,suffixClock,ite_eq_right he,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
     ring
   rw [hClock]
   nlinarith only [hDiv,hPowerClock,hNW,heV,hV,hScale]

theorem fixed_seven_bound (NW NV e : ℕ) (hCount : e+1≤NW) :
 (rawClock (2^7) NW NV e:ℝ)≤clockConstant 7*
   ((Nat.clog 2 (NW+NV+2):ℝ)+2)^2*((NW+NV+2:ℕ):ℝ)^(8/7:ℝ) := by
 simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
   rawClock_bound 7 NW NV e (by decide) hCount

end NLABrentKungRawPowerRuntime
