module

public import SpectralRegularisation.Implementation.PolynomialExpCallerWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpRuntime
open NLAPolynomialClientRuntime NLAPolynomialExpExecution NLAPolynomialExpRound

def clockConstant (a : ℕ) : ℝ := 4*(multiplicationConstant a*(2:ℝ)^exponent a)+1000

theorem logClock_dyadic (k d : ℕ) :
    NLAPolynomialLogExecution.logClock k (2^d) (2^d)=
      d*(2*NLAToomRootExecution.rootClock k (2^d)+48*(2^d)+102)+
        NLAToomRootExecution.rootClock k (2^d)+84*(2^d)+3*d+224 := by
  simp only [NLAPolynomialLogExecution.logClock,NLATruncatedReciprocalMachine.workCapacity,
    max_self,Nat.clog_pow 2 d (by decide)]
  ring

theorem expClock_expansion (k M N : ℕ) :
    let d := Nat.clog 2 (max M N)
    let P := 2^d
    expClock k M N=d*d*(2*NLAToomRootExecution.rootClock k P+48*P+105)+
      d*(2*NLAToomRootExecution.rootClock k P+135*P+317)+3*d+27*P+19*N+122 := by
  dsimp only [expClock]
  rw [roundClock,logClock_dyadic]
  ring

theorem expClock_bound (a M N : ℕ) (ha : 0<a) :
    (expClock (2^a) M N:ℝ)≤clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)^2*(M+N+2:ℕ)^exponent a := by
  let d := Nat.clog 2 (max M N)
  let P := 2^d
  let S := M+N+2
  let J : ℝ := Nat.clog 2 S
  let V : ℝ := (S:ℝ)^exponent a
  let C := multiplicationConstant a
  let Q : ℝ := (2:ℝ)^exponent a
  let A := C*Q
  have hS : 0<S := by dsimp [S];omega
  have hP : 0<P := pow_pos (by decide) _
  have hJ : 0≤J := Nat.cast_nonneg _
  have hC : 0<C := multiplicationConstant_positive a
  have hQ : 0<Q := Real.rpow_pos_of_pos (by norm_num) _
  have hA : 0≤A := by dsimp [A];positivity
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast hS : (1:ℝ)≤S)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hSV : (S:ℝ)≤V := natural_le_power a S (by omega)
  have hPSize : P≤2*S := by
    have h := NLAPolynomialMultipoint.paddedCount_upper (max M N)
    change P<2*max 1 (max M N) at h
    have hMax : max 1 (max M N)≤S := by dsimp [S];omega
    omega
  have hPReal : (P:ℝ)≤2*V := by
    have h : (P:ℝ)≤2*(S:ℝ) := by exact_mod_cast hPSize
    linarith only [h,hSV]
  have hNReal : (N:ℝ)≤V := (by exact_mod_cast (show N≤S by dsimp [S];omega) : (N:ℝ)≤S).trans hSV
  have hdJ : (d:ℝ)≤J := by
    dsimp only [d,J]
    exact_mod_cast Nat.clog_mono_right 2 (by dsimp [S];omega : max M N≤S)
  have hSquare : (d:ℝ)^2≤J^2 := (sq_le_sq₀ (Nat.cast_nonneg _) hJ).mpr hdJ
  have hPower : (P:ℝ)^exponent a≤Q*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤P)
      (by exact_mod_cast hPSize : (P:ℝ)≤2*(S:ℝ))
      ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤S)] using h
  have hRoot := NLAToomBackendRuntime.rootClock_le_real_power a P ha hP
  change (NLAToomRootExecution.rootClock (2^a) P:ℝ)≤C*(P:ℝ)^exponent a at hRoot
  have hT : (NLAToomRootExecution.rootClock (2^a) P:ℝ)≤A*V :=
    hRoot.trans (by simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left hPower hC.le)
  have hInside1 : 2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+48*(P:ℝ)+105≤(2*A+201)*V := by
    nlinarith only [hT,hPReal,hV]
  have hInside2 : 2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+135*(P:ℝ)+317≤(2*A+587)*V := by
    nlinarith only [hT,hPReal,hV]
  have hTail : 27*(P:ℝ)+19*(N:ℝ)+122≤195*V := by nlinarith only [hPReal,hNReal,hV]
  have hMain1 := mul_le_mul hSquare hInside1 (by positivity) (sq_nonneg J)
  have hMain2 := mul_le_mul hdJ hInside2 (by positivity) hJ
  have hThree := mul_le_mul_of_nonneg_left hV (show 0≤3*J by positivity)
  have hAll : (expClock (2^a) M N:ℝ)≤((2*A+201)*J^2+(2*A+590)*J+195)*V := by
    rw [expClock_expansion]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change (d:ℝ)*(d:ℝ)*(2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+48*(P:ℝ)+105)+
      (d:ℝ)*(2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+135*(P:ℝ)+317)+3*(d:ℝ)+27*(P:ℝ)+19*(N:ℝ)+122≤_
    nlinarith only [hMain1,hMain2,hTail,hThree,hdJ]
  have hCoeff : (2*A+201)*J^2+(2*A+590)*J+195≤(4*A+1000)*(J+1)^2 := by
    have hAJ := mul_nonneg hA hJ
    have hAJ2 := mul_nonneg hA (sq_nonneg J)
    nlinarith only [hA,hJ,sq_nonneg J,hAJ,hAJ2]
  exact hAll.trans (mul_le_mul_of_nonneg_right hCoeff (by linarith only [hV]))

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have h := multiplicationConstant_positive a
  dsimp [clockConstant]
  positivity

end NLAPolynomialExpRuntime
