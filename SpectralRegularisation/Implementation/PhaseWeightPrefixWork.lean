module

public import SpectralRegularisation.Implementation.PhaseWeightPadCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightPrefix
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightMetadata NLAPhaseWeightPreparation NLAPhaseWeightPadCalls

theorem prefix_correct (radix K source B : ℕ) (c0 : ℂ) (s : MachineState)
    (hp : s.pc=0) (hK : s.indices 40000=K) (hS : s.indices 40001=source)
    (hB : s.indices 40002=B) (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0) :
    ∃ A exponent ticks f,A=2^exponent ∧ execute (weightProgram radix) ticks s=some f ∧
      f.pc=address radix 3 ∧ Cache radix K source A B f ∧
      f.indices 0=padCount K A ∧ f.indices 1=K ∧ f.indices 16=source ∧ f.indices 17=gPad A B ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c0 ∧ ticks≤1068*A+28 ∧
      (∀ i : ℕ, i<taylorCount A → NLAPolynomialDegree.readComplex f.memory B i=
        (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).coeff i) ∧
      (∀ x : ℕ, x<B ∨ B+2*taylorCount A≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  let u:=callResult radix 1 (frontState {s with pc:=0})
  have he0:=front_call radix s (by simpa only [address,List.take_zero,List.sum_nil] using hp)
  have huK : u.indices 40000=K := by simpa [u,callResult,frontState] using hK
  have huS : u.indices 40001=source := by simpa [u,callResult,frontState] using hS
  have huB : u.indices 40002=B := by simpa [u,callResult,frontState] using hB
  have huZ : u.indices 40003=0 := by simp [u,callResult,frontState]
  have hu15 : u.indices 15=B := by simpa [u,callResult,frontState] using hB
  have huInput : NLAExponentialWeightCoefficientProgram.coefficientInput u=c0 := by
    simpa [u,callResult,frontState,NLAExponentialWeightCoefficientProgram.coefficientInput] using hInput
  obtain ⟨A,exponent,t,v,hA,he1,hpv,hAWord,hTWord,hPos,hLower,hUpper,ht,hTW,hm,hi,hr⟩:=
    weight_call radix B c0 u rfl hu15 huInput
  have hvK : v.indices 40000=K := (hi _ (by decide) (by decide) (by decide)).trans huK
  have hvS : v.indices 40001=source := (hi _ (by decide) (by decide) (by decide)).trans huS
  have hvB : v.indices 40002=B := (hi _ (by decide) (by decide) (by decide)).trans huB
  have hvZ : v.indices 40003=0 := (hi _ (by decide) (by decide) (by decide)).trans huZ
  obtain ⟨he2,hpf,hCache,hmem,hreal,h0,h1,h16,h17,hidx⟩:=
    layout_call radix K source A B v hpv hvK hvS hvB hvZ hAWord hTWord
  let f:=prepared radix 3 (layoutAssignments radix) v
  refine ⟨A,exponent,5+t+22,f,hA,?_,hpf,hCache,h0,h1,h16,h17,
    hPos,hLower,hUpper,by omega,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some];exact he2
  · intro i hn
    rw [hmem]
    exact hTW i (by unfold taylorCount at hn;omega)
  · intro x hx
    rw [hmem]
    have hx':x<B ∨ B+2*(64*A+1)≤x := by simpa only [taylorCount] using hx
    exact hm x hx'
  · intro i hn
    rw [hidx i hn,hi i (by omega) (by omega) (by omega)]
    simp [u,callResult,frontState,Function.update_of_ne (by omega : i≠40003),Function.update_of_ne (by omega : i≠15)]
  · intro r hn
    rw [hreal,hr r (by omega)]
    simp [u,callResult,frontState,Function.update_of_ne (by omega : r≠40),Function.update_of_ne (by omega : r≠41)]

end NLAPhaseWeightPrefix
