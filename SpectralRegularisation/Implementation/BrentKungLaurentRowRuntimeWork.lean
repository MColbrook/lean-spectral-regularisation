module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowCallerWork
public import SpectralRegularisation.Implementation.BrentKungModularProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowRuntime
open NLABrentKungLaurentRowProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := NLABrentKungModularProductRuntime.clockConstant a+
  multiplicationConstant a*(4:ℝ)^exponent a+230

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have hM := NLABrentKungModularProductRuntime.clockConstant_positive a
  have hT := multiplicationConstant_positive a
  unfold clockConstant
  positivity

theorem workspaceEnd_le_linear (radix e P B : ℕ) (he : 0<e)
    (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e) :
    workspaceEnd radix e P B≤B+(603*radix+80)*e := by
  obtain ⟨hPositive,hUpper⟩ := NLABrentKungLaurentPreparationRuntime.capacity_bounds e
  rw [←hCapacity] at hUpper
  exact NLABrentKungLaurentRowSetup.workspaceEnd_le_linear radix e P B (by omega)

theorem rowClock_bound (a e P : ℕ) (ha : 0<a) (he : 0<e)
    (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e) :
    (rowClock (2^a) e P:ℝ)≤clockConstant a*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^exponent a := by
  let V : ℝ := (e:ℝ)^exponent a
  let K : ℝ := (Nat.clog 2 e:ℝ)+2
  let C : ℝ := NLABrentKungModularProductRuntime.clockConstant a
  let B : ℝ := multiplicationConstant a*(4:ℝ)^exponent a
  have hC : 0<C := NLABrentKungModularProductRuntime.clockConstant_positive a
  have hB : 0<B := by dsimp [B];exact mul_pos (multiplicationConstant_positive a) (by positivity)
  obtain ⟨hPositive,hUpper⟩ := NLABrentKungLaurentPreparationRuntime.capacity_bounds e
  rw [←hCapacity] at hPositive hUpper
  have hP : (P:ℝ)≤4*(e:ℝ) := by exact_mod_cast (show P≤4*e by omega)
  have hE : (e:ℝ)≤V := natural_le_power a e (by omega)
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast he : (1:ℝ)≤e)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hV0 : 0≤V := by linarith
  have hK : 1≤K := by
    dsimp [K]
    have h : (0:ℝ)≤Nat.clog 2 e := Nat.cast_nonneg _
    linarith
  have hRoot : (NLAToomRootExecution.rootClock (2^a) P:ℝ)≤B*V := by
    have h := NLAToomBackendRuntime.rootClock_le_real_power a P ha hPositive
    change _≤multiplicationConstant a*(P:ℝ)^exponent a at h
    have hPow : (P:ℝ)^exponent a≤(4:ℝ)^exponent a*V := by
      have h' := Real.rpow_le_rpow (by positivity : (0:ℝ)≤P) hP
        ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
      simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity : (0:ℝ)≤e)] using h'
    calc
      _≤multiplicationConstant a*(P:ℝ)^exponent a := h
      _≤multiplicationConstant a*((4:ℝ)^exponent a*V) :=
        mul_le_mul_of_nonneg_left hPow (multiplicationConstant_positive a).le
      _=B*V := by dsimp [B];ring
  have hTail : 30*(e:ℝ)+19*(P:ℝ)+124≤230*V := by nlinarith only [hP,hE,hV]
  have hRootScale : B*V≤B*K*V := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hB.le) hV0
    simpa only [mul_one] using h
  have hTailScale : 230*V≤230*K*V := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤230)) hV0
    simpa only [mul_one] using h
  have hModular := NLABrentKungModularProductRuntime.productClock_bound a e ha he
  change (NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)≤C*K*V at hModular
  have hExpansion : (rowClock (2^a) e P:ℝ)=
      (NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)+
        (NLAToomRootExecution.rootClock (2^a) P:ℝ)+30*(e:ℝ)+19*(P:ℝ)+124 := by
    simp only [rowClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hExpansion]
  change _≤(C+B+230)*K*V
  nlinarith only [hModular,hRoot,hTail,hRootScale,hTailScale]

theorem fixed_seven_bound (e P : ℕ) (he : 0<e)
    (hCapacity : P=NLABrentKungLaurentPreparationProgram.capacity e) :
    (rowClock (2^7) e P:ℝ)≤clockConstant 7*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    rowClock_bound 7 e P (by decide) he hCapacity

end NLABrentKungLaurentRowRuntime
