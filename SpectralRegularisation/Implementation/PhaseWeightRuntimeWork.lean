module

public import SpectralRegularisation.Implementation.PhaseWeightWordsWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightRuntime
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightExecution NLAPhaseWeightCaller
open NLAPhaseWeightWords
open NLAPolynomialClientRuntime

def clockConstant (power : ℕ) : ℝ :=
  (NLAToomProductBackend.rootConstant (2^power)*(2^power)^2:ℕ)+1206

theorem clockConstant_positive (power : ℕ) : 0<clockConstant power := by
  unfold clockConstant;positivity

theorem weightClock_bound (power K A : ℕ) (hPower : 0<power) :
    (weightClock (2^power) K A:ℝ)≤clockConstant power*(padCount K A:ℝ)^exponent power := by
  let P:=padCount K A
  have hp : 0<P := padCount_positive K A
  have hroot:=NLAToomBackendRuntime.rootClock_le_real_power power P hPower hp
  have hAP : A≤P := by dsimp [P,padCount,taylorCount];omega
  have hnat : 1068*A+38*P+100≤1206*P := by omega
  have hover : ((1068*A+38*P+100:ℕ):ℝ)≤1206*(P:ℝ) := by exact_mod_cast hnat
  have hpow : (P:ℝ)≤(P:ℝ)^exponent power := natural_le_power power P (by omega)
  have hover' : ((1068*A+38*P+100:ℕ):ℝ)≤1206*((P:ℝ)^exponent power) :=
    hover.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hclock : (weightClock (2^power) K A:ℝ)=
      (NLAToomRootExecution.rootClock (2^power) P:ℝ)+((1068*A+38*P+100:ℕ):ℝ) := by
    simp only [weightClock,P,Nat.cast_add];ring
  change (weightClock (2^power) K A:ℝ)≤
    ((NLAToomProductBackend.rootConstant (2^power)*(2^power)^2:ℕ)+1206)*(P:ℝ)^exponent power
  rw [hclock]
  change (NLAToomRootExecution.rootClock (2^power) P:ℝ)≤
    (NLAToomProductBackend.rootConstant (2^power)*(2^power)^2:ℕ)*(P:ℝ)^exponent power at hroot
  nlinarith only [hroot,hover']

theorem weightProgram_words_in_caller_cost (before after : Program) (stop : Instruction)
    (power K source B : ℕ) (hPower : 0<power) (hKpos : 0<K) (hSource : source+2*K≤B)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40000=K)
    (hS : s.indices 40001=source) (hB : s.indices 40002=B) :
    ∃ A exponent ticks f,A=2^exponent ∧
      execute (embedProgram before (weightProgram (2^power)) after stop) ticks s=some f ∧
      (embedProgram before (weightProgram (2^power)) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address (2^power) 8+4) ∧
      (ticks:ℝ)≤clockConstant power*(padCount K A:ℝ)^NLAPolynomialClientRuntime.exponent power ∧
      f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd (2^power) K A B ∧ f.indices 19=A ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget
        (NLAExponentialWeightCoefficientProgram.coefficientInput s)≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ i : ℕ, i<outputCount K A → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=
        (coefficientPolynomial s.memory source K*NLAExponentialWeightApproximation.weightPolynomial
          (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).coeff i) ∧
      (coefficientPolynomial s.memory source K*NLAExponentialWeightApproximation.weightPolynomial
        (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).degree<(outputCount K A:WithBot ℕ) ∧
      (∀ x : ℕ, x<B ∨ workspaceEnd (2^power) K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  have hk : 2≤(2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤power by omega)
    simpa only [pow_one] using h
  obtain ⟨A,exponent,t,f,hA,he,hs,hpf,ht,h0,h15,h17,h19,hPos,hLower,hUpper,hWords,hDeg,hm,hi,hr⟩:=
    weightProgram_words_in_caller before after stop (2^power) K source B hk hKpos hSource s hp hK hS hB
  refine ⟨A,exponent,t,f,hA,he,hs,hpf,?_,h0,h15,h17,h19,hPos,hLower,hUpper,hWords,hDeg,hm,hi,hr⟩
  exact (by exact_mod_cast ht : (t:ℝ)≤weightClock (2^power) K A).trans (weightClock_bound power K A hPower)

end NLAPhaseWeightRuntime
