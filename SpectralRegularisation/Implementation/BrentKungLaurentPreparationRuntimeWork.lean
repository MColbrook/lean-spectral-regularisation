module

public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationCallerWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPreparationRuntime
open NLABrentKungLaurentPreparationProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := 2*(multiplicationConstant a*(2:ℝ)^exponent a)+451

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have h := multiplicationConstant_positive a
  unfold clockConstant
  positivity

theorem capacity_bounds (e : ℕ) : 0<capacity e ∧ capacity e<2*(e+1) := by
  constructor
  · unfold capacity NLATruncatedReciprocalMachine.workCapacity
    positivity
  · have h := NLANewtonDivisionAlgebra.dyadicOrder_lt_twice (e+1)
    simpa only [capacity,NLATruncatedReciprocalMachine.workCapacity,NLANewtonDivisionAlgebra.dyadicOrder,
      Nat.max_self,Nat.max_eq_right (show 1≤e+1 by omega)] using h

theorem preparationClock_bound (a e : ℕ) (ha : 0<a) :
    (preparationClock (2^a) e:ℝ)≤clockConstant a*((Nat.clog 2 (e+1):ℝ)+1)*((e+1:ℕ):ℝ)^exponent a := by
  let n := e+1
  let P := capacity e
  let V : ℝ := (n:ℝ)^exponent a
  let K : ℝ := Nat.clog 2 n
  let A : ℝ := NLAToomRootExecution.rootClock (2^a) P
  let B : ℝ := multiplicationConstant a*(2:ℝ)^exponent a
  obtain ⟨hPositive,hUpper⟩ := capacity_bounds e
  have hP : (P:ℝ)≤2*(n:ℝ) := by exact_mod_cast hUpper.le
  have hN : (n:ℝ)≤V := natural_le_power a n (by dsimp [n];omega)
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast (show 1≤n by dsimp [n];omega))
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hV0 : 0≤V := by linarith
  have hB : 0<B := by dsimp [B];exact mul_pos (multiplicationConstant_positive a) (by positivity)
  have hK : 0≤K := Nat.cast_nonneg _
  have hPow : (P:ℝ)^exponent a≤(2:ℝ)^exponent a*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤P) hP
      ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤n)] using h
  have hRoot : A≤B*V := by
    have h := NLAToomBackendRuntime.rootClock_le_real_power a P ha hPositive
    change A≤multiplicationConstant a*(P:ℝ)^exponent a at h
    calc
      A≤multiplicationConstant a*(P:ℝ)^exponent a := h
      _≤multiplicationConstant a*((2:ℝ)^exponent a*V) :=
        mul_le_mul_of_nonneg_left hPow (multiplicationConstant_positive a).le
      _=B*V := by dsimp [B];ring
  have hInside : 2*A+48*(P:ℝ)+105≤(2*B+201)*V := by nlinarith only [hRoot,hP,hN,hV]
  have hTail : 38*(P:ℝ)+11*(n:ℝ)+163≤250*V := by nlinarith only [hP,hN,hV]
  have hTimes := mul_le_mul_of_nonneg_left hInside hK
  have hAll : K*((2*B+201)*V)+250*V≤(2*B+451)*(K+1)*V := by
    have hExtra : 0≤(2*B+250)*V := by positivity
    have hKV : 0≤K*V := mul_nonneg hK hV0
    nlinarith
  have hExpansion : (preparationClock (2^a) e:ℝ)=K*(2*A+48*(P:ℝ)+105)+38*(P:ℝ)+11*(n:ℝ)+163 := by
    simp only [preparationClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    dsimp [K,A,P,n]
    push_cast
    ring
  rw [hExpansion]
  change _≤(2*B+451)*(K+1)*V
  linarith

theorem fixed_seven_bound (e : ℕ) :
    (preparationClock (2^7) e:ℝ)≤clockConstant 7*((Nat.clog 2 (e+1):ℝ)+1)*
      ((e+1:ℕ):ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    preparationClock_bound 7 e (by decide)

end NLABrentKungLaurentPreparationRuntime
