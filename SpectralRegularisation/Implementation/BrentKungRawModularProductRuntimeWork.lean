module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductRuntime
open NLABrentKungRawModularProductExecution NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ :=
 2*divisionConstant a+NLABrentKungModularProductRuntime.clockConstant a+188

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
 have hD := divisionConstant_positive a
 have hP := NLABrentKungModularProductRuntime.clockConstant_positive a
 dsimp [clockConstant]
 linarith

theorem rawClock_bound (a NP NQ e : ℕ) (ha : 0<a) (he : 0<e) :
 (rawClock (2^a) NP NQ e : ℝ)≤clockConstant a*
   ((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)*((NP+NQ+(e+1):ℕ):ℝ)^exponent a := by
 let U : ℕ := NP+NQ+(e+1)
 let H : ℝ := (Nat.clog 2 U:ℝ)+2
 let V : ℝ := (U:ℝ)^exponent a
 let D : ℝ := divisionConstant a
 let P : ℝ := NLABrentKungModularProductRuntime.clockConstant a
 have hU : 0<U := by dsimp [U];omega
 have hE : e≤U := by dsimp [U];omega
 have hD : 0<D := divisionConstant_positive a
 have hP : 0<P := NLABrentKungModularProductRuntime.clockConstant_positive a
 have hH : 1≤H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
 have hH0 : 0≤H := by linarith
 have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast hU : (1:ℝ)≤U)
   ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
 have hV0 : 0≤V := by linarith
 have hSize : (U:ℝ)≤V := natural_le_power a U (by omega)
 have heV : (e:ℝ)≤V := (by exact_mod_cast hE : (e:ℝ)≤U).trans hSize
 have hk : 2≤(2:ℕ)^a := by
   have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
   simpa only [pow_one] using h
 have hDiv (N : ℕ) (hN : N≤U) :
     (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) N (e+1) e:ℝ)≤D*H*V := by
   have hNat := NLAPolynomialRemainderUniformClock.divisionClock_le_uniform (2^a) N (e+1) e U hk
     hN (by dsimp [U];omega) le_rfl
   calc
     _≤(NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^a) U:ℝ) := by exact_mod_cast hNat
     _≤D*((Nat.clog 2 U:ℝ)+1)*V := uniformDivisionClock_le a U ha hU
     _≤D*H*V := by
       apply mul_le_mul_of_nonneg_right _ hV0
       apply mul_le_mul_of_nonneg_left _ hD.le
       dsimp [H]
       linarith
 have hLogNat : Nat.clog 2 e≤Nat.clog 2 U :=
   Nat.clog_le_of_le_pow (hE.trans (Nat.le_pow_clog (by decide : 1<2) U))
 have hLog : (Nat.clog 2 e:ℝ)+2≤H := by dsimp [H];exact_mod_cast Nat.add_le_add_right hLogNat 2
 have hPower : (e:ℝ)^exponent a≤V := Real.rpow_le_rpow (Nat.cast_nonneg e)
   (by exact_mod_cast hE) ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
 have hProduct : (NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)≤P*H*V := by
   apply (NLABrentKungModularProductRuntime.productClock_bound a e ha he).trans
   exact mul_le_mul (mul_le_mul_of_nonneg_left hLog hP.le) hPower (by positivity) (by positivity)
 have hLeft := hDiv NP (by dsimp [U];omega)
 have hRight := hDiv NQ (by dsimp [U];omega)
 have hScale : V≤H*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH hV0
 have hTail : 38*(e:ℝ)+150≤188*V := by linarith only [heV,hV]
 have hExpansion : (rawClock (2^a) NP NQ e:ℝ)=
     (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) NP (e+1) e:ℝ)+
     (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) NQ (e+1) e:ℝ)+38*(e:ℝ)+
     (NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)+150 := by
   simp only [rawClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw [hExpansion]
 change _≤(2*D+P+188)*H*V
 nlinarith only [hLeft,hRight,hProduct,hTail,hScale]

theorem fixed_seven_bound (NP NQ e : ℕ) (he : 0<e) :
 (rawClock (2^7) NP NQ e:ℝ)≤clockConstant 7*
   ((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)*((NP+NQ+(e+1):ℕ):ℝ)^(8/7:ℝ) := by
 simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
   rawClock_bound 7 NP NQ e (by decide) he

end NLABrentKungRawModularProductRuntime
