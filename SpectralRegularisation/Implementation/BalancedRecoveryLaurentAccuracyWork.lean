module

public import SpectralRegularisation.Implementation.BalancedRecoveryLaurentExecutionWork
public import SpectralRegularisation.Implementation.BalancedCirclePowerSumAccuracyWork

@[expose] public section

/-! The actual stored row attains the manuscript's exact coefficient bits.
The old finite power-sum inequalities are reused with zero repeated credit.
No inverse or trace is added to the ordinary executable input contract. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryLaurentAccuracy
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
open NLABalancedRecoveryInverseExecution NLABalancedRecoveryLaurentProgram
open NLABalancedRecoveryLaurentExecution NLABrentKungTraceFunctional
open NLABalancedCirclePowerWeight NLABalancedCircleLaurentIdentity
open NLABalancedCircleRecoveryPrecision NLABalancedCirclePowerSumAccuracy
open scoped BigOperators

theorem powerExponent_agrees (b m : ℕ) : powerExponent b m=2^(recoveryDepth b m) := by rfl

theorem weighted_sum_accuracy (b m : ℕ) (hm : 2 ≤ m) (roots : Fin m→ℂ)
    (inside : Finset (Fin m)) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*(m:ℝ)*sigma)
    (hInside : ∀ i∈inside,‖roots i‖ ≤ 1-sigma)
    (hOutside : ∀ i : Fin m,i∉inside → 1+sigma ≤ ‖roots i‖) :
    ∀ j < m,‖(∑ i,weightedPower (roots i) (2^(recoveryDepth b m)) j)-
      ∑ i,if i∈inside then (roots i)^j else 0‖ ≤ ((1:ℝ)/2)^(recoveryBits b m) := by
  let S:=rootPolynomial roots
  let N:=powerExponent b m
  have hS : S.Monic:=rootPolynomial_monic roots
  have hDomain : ∀ z : ℂ,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖ := by
    intro z hz
    have hp : (∏ i : Fin m,(z-roots i))=0 := by
      simpa only [S,rootPolynomial,Polynomial.IsRoot,eval_prod,eval_sub,eval_X,eval_C] using hz
    obtain ⟨i,hi,hzi⟩:=Finset.prod_eq_zero_iff.mp hp
    have heq : z=roots i:=sub_eq_zero.mp hzi
    rw [heq]
    by_cases hin : i∈inside
    · exact Or.inl (hInside i hin)
    · exact Or.inr (hOutside i hin)
  have hN : 0<N := by unfold N powerExponent;positivity
  have hc:=NLABalancedCircleInverseResidueAlgebra.separated_residue_coprime S N hN sigma hsigma hDomain
  let D:=(1+X^N)%S
  let T:=partialTransform 0 S D
  let H:=scaledPolynomial T.b (act T S D).1.leadingCoeff
  have hInv : S∣D*H-1:=
    (NLAPolynomialFullGcdInverseAlgebra.computed_inverse S D hS.ne_zero hc).1
  have hAccuracy:=recovery_power_sum_accuracy b m hm roots inside sigma hsigma hGap hInside hOutside H hInv
  intro j hj
  have h:=hAccuracy j hj
  rw [weighted_laurent_coefficient roots (powerExponent b m) j hj H hInv] at h
  simpa only [powerExponent_agrees] using h

theorem laurentProgram_with_accuracy (radix power m b source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m) (sigma : ℝ) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*(m:ℝ)*sigma)
    (hRoots : ∀ z : ℂ,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hSeparate : source+2*(m+1) ≤ B) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i) :
    let K:=recoveryDepth b m
    ∃ ticks final A,execute (laurentProgram radix power) ticks s=some final ∧
      Halted (laurentProgram radix power) final ∧ B ≤ A ∧
      final.indices 0=m ∧
      final.indices 16=NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A ∧
      final.indices 17=NLABrentKungRawLaurentRowProgram.workspaceEnd radix m
        (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A) ∧
      (∀ roots : Fin m→ℂ,S=rootPolynomial roots → ∀ j < m,
        readComplex final.memory (final.indices 16) j=∑ i,weightedPower (roots i) (2^K) j) ∧
      (∀ roots : Fin m→ℂ,S=rootPolynomial roots → ∀ inside : Finset (Fin m),
        (∀ i∈inside,‖roots i‖ ≤ 1-sigma) → (∀ i : Fin m,i∉inside → 1+sigma ≤ ‖roots i‖) →
        ∀ j < m,‖readComplex final.memory (final.indices 16) j-
          ∑ i,if i∈inside then (roots i)^j else 0‖ ≤ ((1:ℝ)/2)^(recoveryBits b m)) ∧
      (∀ i < m+1,readComplex final.memory source i=S.coeff i) ∧
      final.indices 32001=K ∧ final.indices 32012=2^K ∧ final.indices 32010=b ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ r,16020 ≤ r → r∉NLABalancedRecoveryDepthCalls.indexScratch →
        r∉NLADyadicRecoveryPowerExecution.indexScratch →
        r∉[32013,32004,32005,32006] → r∉[32007,32008,32013,32014,32015,32016,32017] →
        final.indices r=s.indices r) ∧
      (∀ r,70 ≤ r → final.registers r=s.registers r) ∧ (ticks:ℝ) ≤ laurentBudget radix power m b := by
  dsimp only
  obtain ⟨ticks,final,A,he,hh,hBA,hCount,hOut,hEnd,hWeighted,hSModel,hK,hN,hBits',hMemory,hIndices,hReals,hClock⟩:=
    laurentProgram_correct radix power m b source B hRadix hPower hm S hS hDegree sigma hsigma hRoots
      hSeparate s hpc hM hBits hSource hB hWords
  refine ⟨ticks,final,A,he,hh,hBA,hCount,hOut,hEnd,hWeighted,?_,hSModel,hK,hN,hBits',hMemory,hIndices,hReals,hClock⟩
  intro roots hFactor inside hInside hOutside j hj
  rw [hWeighted roots hFactor j hj]
  exact weighted_sum_accuracy b m hm roots inside sigma hsigma hGap hInside hOutside j hj

end NLABalancedRecoveryLaurentAccuracy
end
