module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantMovingWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantReductionBoundWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantRuntime
open Polynomial NLAExternalUniformMatrixBackend NLABrentKungDiscriminantMoving
  NLABrentKungGeneralRuntime NLAPolynomialClientRuntime

def rateSize (n : ℕ) : ℕ := 128*(n+1)
def clockConstant (backend : UniformBackend) : ℝ :=
 NLABrentKungPencilReductionRuntime.clockConstant+2*NLABrentKungGeneralRuntime.clockConstant backend+
 2*multiplicationConstant 7+300

theorem clockConstant_positive (backend : UniformBackend) : 0<clockConstant backend := by
 have hP:=NLABrentKungPencilReductionRuntime.clockConstant_positive
 have hG:=NLABrentKungGeneralRuntime.clockConstant_positive backend
 have hM:=multiplicationConstant_positive 7
 unfold clockConstant;linarith

theorem power_le_majorant (backend : UniformBackend) (m U : ℕ) (hU : 0<U) (hm : m≤U) :
 (m:ℝ)^(8/7:ℝ)≤majorant backend U := by
 have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
 have hUOne : (1:ℝ)≤U := by exact_mod_cast hU
 have hp:=Real.rpow_le_rpow (Nat.cast_nonneg m) (show (m:ℝ)≤U by exact_mod_cast hm) (by norm_num : (0:ℝ)≤8/7)
 have he:=Real.rpow_le_rpow_of_exponent_le hUOne (show (8/7:ℝ)≤NLABrentKungBlockRuntime.projectionExponent backend by linarith)
 have hH : (1:ℝ)≤(Nat.clog 2 U:ℝ)+2 := by have:=Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
 have hCube:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hH 3
 have hScale:=mul_le_mul_of_nonneg_right hCube (Real.rpow_nonneg (Nat.cast_nonneg U) (NLABrentKungBlockRuntime.projectionExponent backend))
 exact (hp.trans he).trans (by simpa only [one_pow,one_mul,majorant] using hScale)

theorem natural_le_majorant (backend : UniformBackend) (U : ℕ) (hU : 0<U) : (U:ℝ)≤majorant backend U := by
 have hUOne : (1:ℝ)≤U := by exact_mod_cast hU
 have hp:=Real.rpow_le_rpow_of_exponent_le hUOne (show (1:ℝ)≤8/7 by norm_num)
 have hNatural : (U:ℝ)≤(U:ℝ)^(8/7:ℝ) := by simpa only [Real.rpow_one] using hp
 exact hNatural.trans (power_le_majorant backend U U hU le_rfl)

theorem preprocessing_bound (backend : UniformBackend) (n d NF NV : ℕ) (hd : d≤n)
 (hNF : NF<2*(n+1)) (hNV : NV<2*(n+1)) :
 NLABrentKungPencilReductionExecution.prefixClock 7 n d+
 (NLABrentKungCriticalProgram.criticalClock (2^7) NF NV:ℕ)≤
 NLABrentKungPencilReductionRuntime.clockConstant*majorant backend (rateSize n) := by
 let m:=NLABrentKungPencilReductionRuntime.rateSize n
 let U:=rateSize n
 have hU : 0<U := by dsimp [U,rateSize];omega
 have hm : 0<m := by dsimp [m,NLABrentKungPencilReductionRuntime.rateSize];omega
 have hmU : m≤U := by dsimp [m,NLABrentKungPencilReductionRuntime.rateSize,U,rateSize];omega
 have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
 have hmOne : (1:ℝ)≤m := by exact_mod_cast hm
 have hPower:=Real.rpow_le_rpow_of_exponent_le hmOne (show (8/7:ℝ)≤NLABrentKungBlockRuntime.projectionExponent backend by linarith)
 have hLift : ((Nat.clog 2 m:ℝ)+2)^3*(m:ℝ)^(8/7:ℝ)≤majorant backend m :=
   mul_le_mul_of_nonneg_left hPower (by positivity)
 have hSize:=NLABrentKungGeneralRuntime.majorant_mono backend m U hmU
 have hRaw:=NLABrentKungPencilReductionRuntime.preprocessing_clock_bound n d NF NV hd hNF hNV
 apply hRaw.trans
 simpa only [m,U,mul_assoc] using mul_le_mul_of_nonneg_left (hLift.trans hSize)
   NLABrentKungPencilReductionRuntime.clockConstant_positive.le

theorem moving_tail_bound (backend : UniformBackend) (n count : ℕ) (p q : Polynomial ℂ)
 (s : DeterministicSpectralRegularisation.MachineState)
 (hNF : s.indices 33102<2*(n+1)) (hNV : s.indices 33104<2*(n+1))
 (hNW : s.indices 33106≤8*(n+1)+1) (hNH : s.indices 33100≤n+1)
 (hW : (NLACriticalResultant.criticalPolynomial (NLAGcdPencilReduction.movingNumerator p q)
   (NLAGcdPencilReduction.movingDenominator p q)).natDegree≤2*n)
 (hH : (NLAGcdPencilReduction.stationaryFactor p q).natDegree≤n)
 (hCount : 0<count) (hCountUpper : count≤2*n+2) :
 resultantCost backend p q s+2*(NLAToomRootExecution.rootClock 128 count:ℕ)+57*(count:ℝ)+190≤
 (2*NLABrentKungGeneralRuntime.clockConstant backend+2*multiplicationConstant 7+247)*majorant backend (rateSize n) := by
 let U:=rateSize n
 have hU : 0<U := by dsimp [U,rateSize];omega
 have hFirst : NLABrentKungGeneralRuntime.rateSize (s.indices 33106) (s.indices 33104) (s.indices 33102)
   (NLACriticalResultant.criticalPolynomial (NLAGcdPencilReduction.movingNumerator p q)
     (NLAGcdPencilReduction.movingDenominator p q)).natDegree≤U := by
   dsimp [NLABrentKungGeneralRuntime.rateSize,NLABrentKungRawCommonZeroRuntime.rateSize,U,rateSize];omega
 have hSecond : NLABrentKungGeneralRuntime.rateSize (s.indices 33100) (s.indices 33104) (s.indices 33102)
   (NLAGcdPencilReduction.stationaryFactor p q).natDegree≤U := by
   dsimp [NLABrentKungGeneralRuntime.rateSize,NLABrentKungRawCommonZeroRuntime.rateSize,U,rateSize];omega
 have hCountU : count≤U := by dsimp [U,rateSize];omega
 have hG1:=mul_le_mul_of_nonneg_left (NLABrentKungGeneralRuntime.majorant_mono backend _ U hFirst)
   (NLABrentKungGeneralRuntime.clockConstant_positive backend).le
 have hG2:=mul_le_mul_of_nonneg_left (NLABrentKungGeneralRuntime.majorant_mono backend _ U hSecond)
   (NLABrentKungGeneralRuntime.clockConstant_positive backend).le
 have hRoot : (NLAToomRootExecution.rootClock 128 count:ℝ)≤multiplicationConstant 7*majorant backend U := by
   have ht:=NLAToomBackendRuntime.rootClock_le_real_power 7 count (by decide) hCount
   have ht' : (NLAToomRootExecution.rootClock 128 count:ℝ)≤multiplicationConstant 7*(count:ℝ)^(8/7:ℝ) := by
     simpa only [multiplicationConstant,Nat.cast_ofNat,show (2:ℕ)^7=128 by norm_num,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using ht
   exact ht'.trans (mul_le_mul_of_nonneg_left (power_le_majorant backend count U hU hCountU)
     (multiplicationConstant_positive 7).le)
 have hNatural : (count:ℝ)≤majorant backend U :=
   (show (count:ℝ)≤U by exact_mod_cast hCountU).trans (natural_le_majorant backend U hU)
 have hOne:=NLABrentKungGeneralRuntime.majorant_ge_one backend U hU
 dsimp only [resultantCost]
 change _≤(2*NLABrentKungGeneralRuntime.clockConstant backend+2*multiplicationConstant 7+247)*majorant backend U
 nlinarith only [hG1,hG2,hRoot,hNatural,hOne]

end NLABrentKungDiscriminantRuntime
