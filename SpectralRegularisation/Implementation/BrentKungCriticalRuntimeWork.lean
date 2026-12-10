module

public import SpectralRegularisation.Implementation.BrentKungCriticalCallerWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section
noncomputable section
namespace NLABrentKungCriticalRuntime
open NLABrentKungCriticalProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := 2*multiplicationConstant a+420

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
 have h:=multiplicationConstant_positive a
 unfold clockConstant;linarith

theorem criticalClock_bound (a NF NV : ℕ) (ha : 0<a) :
 (criticalClock (2^a) NF NV:ℝ)≤clockConstant a*(capacity NF NV:ℝ)^exponent a := by
 let N:=capacity NF NV
 have hN : 0<N := by unfold N capacity;omega
 have hRoot:=NLAToomBackendRuntime.rootClock_le_real_power a N ha hN
 change (NLAToomRootExecution.rootClock (2^a) N:ℝ)≤multiplicationConstant a*(N:ℝ)^exponent a at hRoot
 have hSize : (N:ℝ)≤(N:ℝ)^exponent a:=natural_le_power a N (by omega)
 have hOne : 1≤(N:ℝ)^exponent a:=Real.one_le_rpow (by exact_mod_cast hN : (1:ℝ)≤N)
   (le_trans (by norm_num : (0:ℝ)≤1) (exponent_ge_one a))
 have hExpansion : (criticalClock (2^a) NF NV:ℝ)=2*(NLAToomRootExecution.rootClock (2^a) N:ℝ)+164*(N:ℝ)+256 := by
   simp only [criticalClock,N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw [hExpansion]
 change _≤(2*multiplicationConstant a+420)*(N:ℝ)^exponent a
 nlinarith only [hRoot,hSize,hOne]

theorem fixed_seven_bound (NF NV : ℕ) :
 (criticalClock (2^7) NF NV:ℝ)≤clockConstant 7*(capacity NF NV:ℝ)^(8/7:ℝ) := by
 simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using criticalClock_bound 7 NF NV (by decide)

end NLABrentKungCriticalRuntime
