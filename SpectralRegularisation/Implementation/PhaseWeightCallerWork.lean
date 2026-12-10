module

public import SpectralRegularisation.Implementation.PhaseWeightExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightCaller
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightExecution

theorem weightProgram_in_caller (before after : Program) (stop : Instruction)
    (radix K source B : ℕ) (hk : 2 ≤ radix) (g : Polynomial ℂ) (c0 : ℂ)
    (hg : g.natDegree<K) (hSource : source+2*K≤B)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40000=K) (hS : s.indices 40001=source)
    (hB : s.indices 40002=B) (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0)
    (hG : ∀ i : ℕ, i<K → NLAPolynomialDegree.readComplex s.memory source i=g.coeff i) :
    ∃ A exponent ticks f,A=2^exponent ∧
      execute (embedProgram before (weightProgram radix) after stop) ticks s=some f ∧
      (embedProgram before (weightProgram radix) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address radix 8+4) ∧ ticks≤weightClock radix K A ∧
      f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd radix K A B ∧ f.indices 19=A ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c0 ∧
      (∀ i : ℕ, i<outputCount K A → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=
        (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).coeff i) ∧
      (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).degree<(outputCount K A:WithBot ℕ) ∧
      (∀ x : ℕ, x<B ∨ workspaceEnd radix K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨A,exponent,t,f,hA,he,hh,hpf,ht,h0,h15,h17,h19,hPos,hLower,hUpper,hWords,hDeg,hm,hi,hr⟩:=
    weightProgram_correct radix K source B hk g c0 hg hSource initial rfl hK hS hB hInput hG
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨A,exponent,t,relocateState before.length f,hA,?_,?_,?_,ht,h0,h15,h17,h19,
    hPos,hLower,hUpper,hWords,hDeg,hm,hi,hr⟩
  · simpa only [hstart] using embedProgram_execute before (weightProgram radix) after stop t initial f he
  · exact embedProgram_halt_target before (weightProgram radix) after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseWeightCaller
