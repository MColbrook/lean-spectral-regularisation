module

public import SpectralRegularisation.Implementation.BrentKungModularProductCallerWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularProductRuntime
open NLABrentKungModularProductProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ :=
  multiplicationConstant a+divisionConstant a*(2:ℝ)^exponent a+105

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have hM := multiplicationConstant_positive a
  have hD := divisionConstant_positive a
  unfold clockConstant
  positivity

theorem productClock_bound (a e : ℕ) (ha : 0<a) (he : 0<e) :
    (productClock (2^a) e:ℝ) ≤
      clockConstant a*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^exponent a := by
  let V : ℝ := (e:ℝ)^exponent a
  let K : ℝ := (Nat.clog 2 e:ℝ)+2
  let C : ℝ := multiplicationConstant a
  let D : ℝ := divisionConstant a*(2:ℝ)^exponent a
  have hC : 0<C := multiplicationConstant_positive a
  have hD : 0<D := by dsimp [D];exact mul_pos (divisionConstant_positive a) (by positivity)
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast he : (1:ℝ)≤e)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hV0 : 0≤V := by linarith
  have hE : (e:ℝ)≤V := natural_le_power a e (by omega)
  have hK : 1≤K := by
    dsimp [K]
    have h : (0:ℝ)≤Nat.clog 2 e := Nat.cast_nonneg _
    linarith
  have hK0 : 0≤K := by linarith
  have hk : 2≤(2:ℕ)^a := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
    simpa only [pow_one] using h
  have hDiv := NLAPolynomialRemainderUniformClock.divisionClock_le_uniform (2^a)
    (productCount e) (e+1) e (2*e) hk (by unfold productCount;omega) (by omega) (by omega)
  have hDivReal := uniformDivisionClock_le a (2*e) ha (by omega)
  have hPower : (2*e:ℕ) ≤ 2^(Nat.clog 2 e+1) := by
    have h := Nat.le_pow_clog (by decide : 1<2) e
    rw [pow_succ]
    omega
  have hLog : Nat.clog 2 (2*e)≤Nat.clog 2 e+1 := Nat.clog_le_of_le_pow hPower
  have hLogReal : (Nat.clog 2 (2*e):ℝ)+1≤K := by
    dsimp [K]
    exact_mod_cast (show Nat.clog 2 (2*e)+1≤Nat.clog 2 e+2 by omega)
  have hScaledPower : ((2*e:ℕ):ℝ)^exponent a=(2:ℝ)^exponent a*V := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤e)]
  have hDivBound : (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) (productCount e) (e+1) e:ℝ)≤D*K*V := by
    calc
      _ ≤ (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^a) (2*e):ℝ) := by exact_mod_cast hDiv
      _ ≤ divisionConstant a*((Nat.clog 2 (2*e):ℝ)+1)*((2*e:ℕ):ℝ)^exponent a := hDivReal
      _ ≤ divisionConstant a*K*((2:ℝ)^exponent a*V) := by
        rw [hScaledPower]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLogReal (divisionConstant_positive a).le) (by positivity)
      _ = D*K*V := by dsimp [D];ring
  have hRoot := NLAToomBackendRuntime.rootClock_le_real_power a e ha he
  change (NLAToomRootExecution.rootClock (2^a) e:ℝ)≤C*V at hRoot
  have hTail : 19*(e:ℝ)+86≤105*V := by linarith only [hE,hV]
  have hRootScale : C*V≤C*K*V := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hC.le) hV0
    simpa only [mul_one] using h
  have hTailScale : 105*V≤105*K*V := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤105)) hV0
    simpa only [mul_one] using h
  have hLength : (productAssignments (2^a)).length+remainderAssignments.length+returnAssignments.length=32 := rfl
  have hExpansion : (productClock (2^a) e:ℝ)=
      (NLAToomRootExecution.rootClock (2^a) e:ℝ)+
        (NLAPolynomialRemainderNodeCalls.divisionClock (2^a) (productCount e) (e+1) e:ℝ)+19*(e:ℝ)+86 := by
    unfold productClock
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change _+_+19*(e:ℝ)+54+21+8+3=_
    ring
  rw [hExpansion]
  change _≤(C+D+105)*K*V
  nlinarith only [hRoot,hDivBound,hTail,hRootScale,hTailScale]

theorem fixed_seven_bound (e : ℕ) (he : 0<e) :
    (productClock (2^7) e:ℝ)≤clockConstant 7*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    productClock_bound 7 e (by decide) he

end NLABrentKungModularProductRuntime
