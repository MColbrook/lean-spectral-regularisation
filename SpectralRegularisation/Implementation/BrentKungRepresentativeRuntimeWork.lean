module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeRuntime
open NLAExternalUniformMatrixBackend NLABrentKungRepresentativeExecution NLABrentKungBlockRuntime

def clockConstant (backend : UniformBackend) : ℝ :=
 NLABrentKungRawModularProductRuntime.clockConstant 7+
 NLABrentKungCharacteristicRuntime.clockConstant backend+17

theorem clockConstant_positive (backend : UniformBackend) : 0<clockConstant backend := by
 have := NLABrentKungRawModularProductRuntime.clockConstant_positive 7
 have := NLABrentKungCharacteristicRuntime.clockConstant_positive backend
 unfold clockConstant
 linarith

theorem representativeClock_bound (backend : UniformBackend) (NP NQ e : ℕ) (he : 0<e) :
 representativeClock backend (2^7) NP NQ e≤clockConstant backend*
   ((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)^2*
   ((NP+NQ+(e+1):ℕ):ℝ)^projectionExponent backend := by
 let U : ℕ := NP+NQ+(e+1)
 let H : ℝ := (Nat.clog 2 U:ℝ)+2
 let V : ℝ := (U:ℝ)^projectionExponent backend
 let R : ℝ := NLABrentKungRawModularProductRuntime.clockConstant 7
 let C : ℝ := NLABrentKungCharacteristicRuntime.clockConstant backend
 have hU : 1≤(U:ℝ) := by exact_mod_cast (show 1≤U by dsimp [U];omega)
 have hGamma := projectionExponent_bounds backend
 have hH : 1≤H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
 have hH0 : 0≤H := by linarith
 have hHH : H≤H^2 := by nlinarith only [hH]
 have hHsq : 1≤H^2 := by nlinarith only [hH]
 have hV : 1≤V := Real.one_le_rpow hU (by linarith)
 have hV0 : 0≤V := by linarith
 have hR : 0<R := NLABrentKungRawModularProductRuntime.clockConstant_positive 7
 have hC : 0<C := NLABrentKungCharacteristicRuntime.clockConstant_positive backend
 have hSmall : (U:ℝ)^(8/7:ℝ)≤V :=
   Real.rpow_le_rpow_of_exponent_le hU (by linarith : (8/7:ℝ)≤projectionExponent backend)
 have hRaw : (NLABrentKungRawModularProductExecution.rawClock (2^7) NP NQ e:ℝ)≤R*H^2*V := by
   apply (NLABrentKungRawModularProductRuntime.fixed_seven_bound NP NQ e he).trans
   exact mul_le_mul (mul_le_mul_of_nonneg_left hHH hR.le) hSmall (by positivity) (by positivity)
 have hSize : e+1≤U := by dsimp [U];omega
 have hLogNat : Nat.clog 2 (e+1)≤Nat.clog 2 U :=
   Nat.clog_le_of_le_pow (hSize.trans (Nat.le_pow_clog (by decide : 1<2) U))
 have hLog : (Nat.clog 2 (e+1):ℝ)+2≤H := by dsimp [H];exact_mod_cast Nat.add_le_add_right hLogNat 2
 have hLog0 : 0≤(Nat.clog 2 (e+1):ℝ)+2 := by positivity
 have hLogSq : ((Nat.clog 2 (e+1):ℝ)+2)^2≤H^2 := by nlinarith only [hLog,hLog0,hH0]
 have hPower : ((e+1:ℕ):ℝ)^projectionExponent backend≤V :=
   Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hSize) (by linarith)
 have hChar : NLABrentKungCharacteristicProgram.characteristicClock backend (2^7) e≤C*H^2*V := by
   apply (NLABrentKungCharacteristicRuntime.characteristicClock_bound backend e he).trans
   exact mul_le_mul (mul_le_mul_of_nonneg_left hLogSq hC.le) hPower (by positivity) (by positivity)
 have hAtLeast : 1≤H^2*V := by nlinarith only [hHsq,hV]
 unfold representativeClock
 change _≤(R+C+17)*H^2*V
 nlinarith only [hRaw,hChar,hAtLeast]

end NLABrentKungRepresentativeRuntime
