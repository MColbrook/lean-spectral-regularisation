module

public import SpectralRegularisation.Implementation.BrentKungModularPowerClockWork
public import SpectralRegularisation.Implementation.BrentKungModularProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerRuntime
open NLABrentKungModularPowerClock NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := 2*NLABrentKungModularProductRuntime.clockConstant a+200

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
 have h := NLABrentKungModularProductRuntime.clockConstant_positive a
 dsimp [clockConstant]
 linarith

/-- The saturation exponent is at most e+1. The honest general clock retains
its linear exponent term; this source-specific bound absorbs that term. -/
theorem powerClock_bound (a e n : ℕ) (ha : 0<a) (he : 0<e) (hn : n≤e+1) :
 (powerClock (2^a) e n : ℝ)≤
   clockConstant a*((Nat.clog 2 (e+2):ℝ)+2)^2*(e:ℝ)^exponent a := by
 let C : ℝ := NLABrentKungModularProductRuntime.clockConstant a
 let H : ℝ := (Nat.clog 2 (e+2):ℝ)+2
 let V : ℝ := (e:ℝ)^exponent a
 let P : ℝ := NLABrentKungModularProductProgram.productClock (2^a) e
 have hC : 0<C := NLABrentKungModularProductRuntime.clockConstant_positive a
 have hH : 1≤H := by dsimp [H];have h := (Nat.cast_nonneg (Nat.clog 2 (e+2)) : (0:ℝ)≤_);linarith
 have hH0 : 0≤H := by linarith
 have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast he : (1:ℝ)≤e)
   ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
 have hV0 : 0≤V := by linarith
 have hE : (e:ℝ)≤V := natural_le_power a e (by omega)
 have hN : (n:ℝ)≤2*(e:ℝ) := by exact_mod_cast (show n≤2*e by omega)
 have hLog (x : ℕ) (hx : x≤e+2) : Nat.clog 2 x≤Nat.clog 2 (e+2) :=
   Nat.clog_le_of_le_pow (hx.trans (Nat.le_pow_clog (by decide : 1<2) (e+2)))
 have hLogE : (Nat.clog 2 e:ℝ)+2≤H := by
   dsimp [H]
   exact_mod_cast (show Nat.clog 2 e+2≤Nat.clog 2 (e+2)+2 from Nat.add_le_add_right (hLog e (by omega)) 2)
 have hLogN : (Nat.clog 2 (n+1):ℝ)≤H := by
   have h : (Nat.clog 2 (n+1):ℝ)≤Nat.clog 2 (e+2) := by exact_mod_cast hLog (n+1) (by omega)
   dsimp [H]
   linarith
 have hLogN0 : (0:ℝ)≤Nat.clog 2 (n+1) := Nat.cast_nonneg _
 have hProduct : P≤C*H*V := by
   have h := NLABrentKungModularProductRuntime.productClock_bound a e ha he
   change P≤C*((Nat.clog 2 e:ℝ)+2)*V at h
   exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogE hC.le) hV0)
 have hTailRound : 24*(e:ℝ)+58≤82*V := by linarith only [hE,hV]
 have hTailScale : 82*V≤82*H*V := by
   have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ)≤82)) hV0
   simpa only [mul_one] using h
 have hRound : 2*P+24*(e:ℝ)+58≤(2*C+82)*H*V := by
   nlinarith only [hProduct,hTailRound,hTailScale]
 have hRoundTimes : (2*P+24*(e:ℝ)+58)*(Nat.clog 2 (n+1):ℝ)≤(2*C+82)*H^2*V := by
   calc
     _≤((2*C+82)*H*V)*(Nat.clog 2 (n+1):ℝ) := mul_le_mul_of_nonneg_right hRound hLogN0
     _≤((2*C+82)*H*V)*H := mul_le_mul_of_nonneg_left hLogN (by positivity)
     _=(2*C+82)*H^2*V := by ring
 have hTail : 3*(n:ℝ)+20*(e:ℝ)+46≤72*V := by linarith only [hN,hE,hV]
 have hSquare : 1≤H^2 := by nlinarith only [hH]
 have hScale : V≤H^2*V := by
   simpa only [one_mul] using mul_le_mul_of_nonneg_right hSquare hV0
 have hClosed : (powerClock (2^a) e n:ℝ)≤
   (2*P+24*(e:ℝ)+58)*(Nat.clog 2 (n+1):ℝ)+3*(n:ℝ)+20*(e:ℝ)+46 := by
   dsimp [P]
   exact_mod_cast NLABrentKungModularPowerClock.powerClock_bound (2^a) e n
 change _≤(2*C+200)*H^2*V
 nlinarith only [hClosed,hRoundTimes,hTail,hScale]

theorem fixed_seven_bound (e n : ℕ) (he : 0<e) (hn : n≤e+1) :
 (powerClock (2^7) e n:ℝ)≤
   clockConstant 7*((Nat.clog 2 (e+2):ℝ)+2)^2*(e:ℝ)^(8/7:ℝ) := by
 simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
   powerClock_bound 7 e n (by decide) he hn

end NLABrentKungModularPowerRuntime
