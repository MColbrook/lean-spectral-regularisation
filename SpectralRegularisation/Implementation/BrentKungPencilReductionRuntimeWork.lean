module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionExecutionWork
public import SpectralRegularisation.Implementation.BrentKungRawSaturationCostWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionRuntime
open NLAPolynomialClientRuntime NLABrentKungPencilReductionExecution

def rateSize (n : ℕ) : ℕ := 4*(n+1)+1

def clockConstant : ℝ := |NLAPolynomialFullGcdOuterRate.monicClockConstant 7|+
 2*divisionConstant 7+NLABrentKungCriticalRuntime.clockConstant 7+500

theorem clockConstant_positive : 0<clockConstant := by
 have hd:=divisionConstant_positive 7
 have hc:=NLABrentKungCriticalRuntime.clockConstant_positive 7
 have hg:=abs_nonneg (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)
 unfold clockConstant;linarith

/-- The actual GCD, both actual divisions, all charged assignments and the
actual derivative/product kernel have a uniform fixed-code 8/7 rate. -/
theorem preprocessing_clock_bound (n d NF NV : ℕ) (hd : d≤n)
 (hNF : NF<2*(n+1)) (hNV : NV<2*(n+1)) :
 prefixClock 7 n d+(NLABrentKungCriticalProgram.criticalClock (2^7) NF NV:ℕ)≤
 clockConstant*((Nat.clog 2 (rateSize n):ℝ)+2)^3*(rateSize n:ℝ)^(8/7:ℝ) := by
 let U:=rateSize n
 let H : ℝ := (Nat.clog 2 U:ℝ)+2
 let V : ℝ := (U:ℝ)^(8/7:ℝ)
 let G:=|NLAPolynomialFullGcdOuterRate.monicClockConstant 7|
 let D:=divisionConstant 7
 let A:=NLABrentKungCriticalRuntime.clockConstant 7
 have hU0 : 0<U := by dsimp [U,rateSize];omega
 have hU : 1≤(U:ℝ) := by exact_mod_cast hU0
 have hH : 1≤H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
 have hH0 : 0≤H := by linarith
 have hH2 : 1≤H^2 := by nlinarith only [hH]
 have hH3 : 1≤H^3 := by
   have hx:=mul_le_mul hH hH2 (by norm_num : (0:ℝ)≤1) hH0
   nlinarith only [hx]
 have hH13 : H≤H^3 := by
   have hx:=mul_le_mul_of_nonneg_left hH2 hH0
   nlinarith only [hx]
 have hV : 1≤V := Real.one_le_rpow hU (by norm_num)
 have hV0 : 0≤V := by linarith
 have hNat : (U:ℝ)≤V := by
   simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
     natural_le_power 7 U (by omega)
 have hG : 0≤G := abs_nonneg _
 have hD : 0<D := divisionConstant_positive 7
 have hA : 0<A := NLABrentKungCriticalRuntime.clockConstant_positive 7
 have hLog (m : ℕ) (hm : m≤U) : (Nat.clog 2 m:ℝ)+2≤H := by
   dsimp [H];exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hm) 2
 have hPow (m : ℕ) (hm : m≤U) : (m:ℝ)^(8/7:ℝ)≤V :=
   Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) (by norm_num)
 have hGLog : ((Nat.clog 2 (2*((n+1)+(n+1))+1):ℝ)+1)^3≤H^3 := by
   have hx:=hLog (2*((n+1)+(n+1))+1) (by dsimp [U,rateSize];omega)
   exact pow_le_pow_left₀ (by positivity) (by linarith) 3
 have hGPower : ((2*((n+1)+(n+1)):ℕ):ℝ)^(1+(7:ℝ)⁻¹)≤V := by
   simpa only [show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
     hPow (2*((n+1)+(n+1))) (by dsimp [U,rateSize];omega)
 have hGcd : NLABrentKungPencilReductionGcdCall.gcdClock 7 n≤G*H^3*V := by
   unfold NLABrentKungPencilReductionGcdCall.gcdClock
   apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
     (le_abs_self (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)) (by positivity)) (by positivity)).trans
   exact mul_le_mul (mul_le_mul_of_nonneg_left hGLog hG) hGPower (by positivity) (by positivity)
 have hN : n+1≤U := by dsimp [U,rateSize];omega
 have hQ : d+1≤U := by omega
 have hDivNat:=NLABrentKungRawSaturationCost.divisionClock_le_uniform 7 (n+1) (d+1) d U
   (by norm_num) hN hQ le_rfl
 change NLABrentKungPencilReductionDivisionCall.divisionClock 7 (n+1) (d+1) d≤
   NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U+200*U at hDivNat
 have hUniform : (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U:ℝ)≤D*H^3*V := by
   have hx:=uniformDivisionClock_le 7 U (by decide) hU0
   have hl : (Nat.clog 2 U:ℝ)+1≤H^3 := by dsimp [H] at hH13 ⊢;linarith
   have hs : (U:ℝ)^exponent 7=V := by
     simp only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num,V]
   rw [hs] at hx
   exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hD.le) hV0)
 have hDiv : (NLABrentKungPencilReductionDivisionCall.divisionClock 7 (n+1) (d+1) d:ℝ)≤D*H^3*V+200*(U:ℝ) := by
   have hx : (NLABrentKungPencilReductionDivisionCall.divisionClock 7 (n+1) (d+1) d:ℝ)≤
       (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U:ℝ)+200*(U:ℝ) := by exact_mod_cast hDivNat
   linarith
 have hCapacity : NLABrentKungCriticalProgram.capacity NF NV≤U := by
   dsimp [NLABrentKungCriticalProgram.capacity,U,rateSize];omega
 have hCritical : (NLABrentKungCriticalProgram.criticalClock (2^7) NF NV:ℝ)≤A*V :=
   (NLABrentKungCriticalRuntime.fixed_seven_bound NF NV).trans
     (mul_le_mul_of_nonneg_left (hPow _ hCapacity) hA.le)
 have hSetup : setupCost 7=57 := rfl
 have hScale : V≤H^3*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH3 hV0
 have hTail : 400*(U:ℝ)+57≤500*V := by linarith only [hNat,hV]
 have hCriticalScale : A*V≤A*H^3*V := by
   simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hScale hA.le
 dsimp only [prefixClock]
 rw [hSetup]
 change _≤(G+2*D+A+500)*H^3*V
 have hCritical128 : (NLABrentKungCriticalProgram.criticalClock 128 NF NV:ℝ)≤A*V := hCritical
 norm_num only [Nat.cast_ofNat]
 nlinarith only [hGcd,hDiv,hCritical,hCritical128,hCriticalScale,hScale,hTail]

end NLABrentKungPencilReductionRuntime
