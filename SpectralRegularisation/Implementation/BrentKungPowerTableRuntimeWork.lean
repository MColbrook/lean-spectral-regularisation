module

public import SpectralRegularisation.Implementation.BrentKungPowerTableCallerWork
public import SpectralRegularisation.Implementation.BrentKungModularProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableRuntime
open NLABrentKungPowerTableProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := NLABrentKungModularProductRuntime.clockConstant a+57

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have h := NLABrentKungModularProductRuntime.clockConstant_positive a
  unfold clockConstant
  linarith

theorem tableClock_bound (a e steps : ℕ) (ha : 0<a) (he : 0<e) :
    (tableClock (2^a) e steps:ℝ)≤
      clockConstant a*((steps:ℝ)+1)*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^exponent a := by
  let V : ℝ := (e:ℝ)^exponent a
  let K : ℝ := (Nat.clog 2 e:ℝ)+2
  let C : ℝ := NLABrentKungModularProductRuntime.clockConstant a
  have hC : 0<C := NLABrentKungModularProductRuntime.clockConstant_positive a
  have hE : (e:ℝ)≤V := natural_le_power a e (by omega)
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast he : (1:ℝ)≤e)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hK : 1≤K := by
    dsimp [K]
    have h : (0:ℝ)≤Nat.clog 2 e := Nat.cast_nonneg _
    linarith
  have hKV : V≤K*V := by nlinarith only [hK,hV]
  have hProduct := NLABrentKungModularProductRuntime.productClock_bound a e ha he
  change (NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)≤C*K*V at hProduct
  have hProductScaled := mul_le_mul_of_nonneg_left hProduct (show (0:ℝ)≤steps from Nat.cast_nonneg _)
  have hExtra : 15*(steps:ℝ)+8*(e:ℝ)*((steps:ℝ)+1)+34≤57*((steps:ℝ)+1)*K*V := by
    have hSteps : (0:ℝ)≤steps := Nat.cast_nonneg _
    have hS1 : 1≤(steps:ℝ)+1 := by linarith
    have hS := mul_le_mul_of_nonneg_left hKV (by positivity : (0:ℝ)≤(steps:ℝ)+1)
    have hE1 := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ)≤(steps:ℝ)+1)
    nlinarith only [hV,hS1,hS,hE1]
  have hPadded : C*(steps:ℝ)*K*V≤C*((steps:ℝ)+1)*K*V := by
    have h : 0≤C*K*V := by positivity
    nlinarith
  have hExpansion : (tableClock (2^a) e steps:ℝ)=
      (steps:ℝ)*(NLABrentKungModularProductProgram.productClock (2^a) e:ℝ)+
        15*(steps:ℝ)+8*(e:ℝ)*((steps:ℝ)+1)+34 := by
    simp only [tableClock,tableWords,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [hExpansion]
  change _≤(C+57)*((steps:ℝ)+1)*K*V
  nlinarith only [hProductScaled,hPadded,hExtra]

theorem fixed_seven_bound (e steps : ℕ) (he : 0<e) :
    (tableClock (2^7) e steps:ℝ)≤clockConstant 7*((steps:ℝ)+1)*
      ((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    tableClock_bound 7 e steps (by decide) he

end NLABrentKungPowerTableRuntime
