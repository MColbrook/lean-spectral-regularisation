module

public import SpectralRegularisation.Implementation.PhaseWeightCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightPreparation
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode

def frontState (s : MachineState) : MachineState :=
  let ix:=Function.update (Function.update s.indices 40003 0) 15 (s.indices 40002)
  let re:=Function.update s.registers 40 (s.registers 20)
  {s with pc:=4,indices:=ix,registers:=Function.update re 41 (s.registers 21)}

theorem front_execute (s : MachineState) (hp : s.pc=0) :
    execute front 4 s=some (frontState s) := by
  simp [execute,step,front,hp,frontState]

theorem front_halted (s : MachineState) : Halted front (frontState s) := by
  simp [Halted,front,frontState]

theorem front_fields (K source B : ℕ) (s : MachineState)
    (hK : s.indices 40000=K) (hS : s.indices 40001=source) (hB : s.indices 40002=B) :
    (frontState s).indices 40000=K ∧ (frontState s).indices 40001=source ∧
      (frontState s).indices 40002=B ∧ (frontState s).indices 40003=0 ∧
      (frontState s).indices 15=B ∧ (frontState s).memory=s.memory ∧
      (∀ i : ℕ, 40100 ≤ i → (frontState s).indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → (frontState s).registers r=s.registers r) := by
  refine ⟨by simpa [frontState] using hK,by simpa [frontState] using hS,
    by simpa [frontState] using hB,by simp [frontState],by simpa [frontState] using hB,rfl,?_,?_⟩
  · intro i hi
    simp [frontState,Function.update_of_ne (by omega : i≠40003),Function.update_of_ne (by omega : i≠15)]
  · intro r hr
    simp [frontState,Function.update_of_ne (by omega : r≠40),Function.update_of_ne (by omega : r≠41)]

theorem front_call (radix : ℕ) (s : MachineState) (hp : s.pc=address radix 0) :
    execute (weightProgram radix) 5 s=some (callResult radix 1 (frontState {s with pc:=0})) := by
  exact execute_call radix 0 1 front (by decide) rfl s
    (frontState {s with pc:=0}) hp 4 (front_execute _ rfl) (front_halted _)

theorem weight_call (radix B : ℕ) (c0 : ℂ) (s : MachineState)
    (hp : s.pc=address radix 1) (hB : s.indices 15=B)
    (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0) :
    ∃ A exponent ticks f,A=2^exponent ∧ execute (weightProgram radix) ticks s=some f ∧
      f.pc=address radix 2 ∧ f.indices 17=A ∧ f.indices 16=64*A+1 ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c0 ∧ ticks≤1068*A+1 ∧
      (∀ i : ℕ, i≤64*A → NLAPolynomialDegree.readComplex f.memory B i=
        (NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).coeff i) ∧
      (∀ x : ℕ, x<B ∨ B+2*(64*A+1)≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 9 ≤ i → i≠16 → i≠17 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 10 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨A,exponent,u,hA,he,hh,hpu,hAWord,hCount,hPos,hLower,hUpper,ht,hWords,hm,hi,hr⟩:=
    NLADyadicWeightBudget.weightPreprocessProgram_correct B c0 {s with pc:=0} rfl hB hInput
  have hc:=execute_call radix 1 2 NLADyadicWeightBudget.weightPreprocessProgram (by decide) rfl
    s u hp (3*exponent+16*(64*A+1)+25) he hh
  refine ⟨A,exponent,3*exponent+16*(64*A+1)+25+1,callResult radix 2 u,hA,hc,rfl,
    hAWord,hCount,hPos,hLower,hUpper,by omega,?_,hm,hi,hr⟩
  intro i hci
  apply Complex.ext
  · simpa [NLAPolynomialDegree.readComplex,callResult] using (hWords i hci).1
  · simpa [NLAPolynomialDegree.readComplex,callResult] using (hWords i hci).2

end NLAPhaseWeightPreparation
