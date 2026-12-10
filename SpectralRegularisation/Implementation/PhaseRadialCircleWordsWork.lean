module

public import SpectralRegularisation.Implementation.PhaseRadialCircleExecutionWork
public import SpectralRegularisation.Implementation.PhaseWeightWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRadialCircleWords
open DeterministicSpectralRegularisation NLAPhaseRadialCircleProgram NLAPhaseRadialCircleExecution NLAPhaseWeightWords

theorem radialCircleProgram_words_correct (k K source B : ℕ) (hk : 2 ≤ k)
    (r : ℝ) (hKpos : 0<K) (hBefore : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40300=K)
    (hS : s.indices 40301=source) (hB : s.indices 40302=B)
    (hr : s.registers 43=r)
 :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (radialCircleProgram k) ticks s=some f ∧ Halted (radialCircleProgram k) f ∧
      ticks ≤ wholeClock k K A ∧
      j<NLAPhaseMultipointProgram.sampleCount (NLAPhaseWeightLayout.outputCount K A) ∧ f.indices 1=j ∧
      f.indices 40101=NLAPhaseWeightLayout.workspaceEnd k K A (B+2*K) ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample
        (NLAPhaseMultipointProgram.mesh (NLAPhaseWeightLayout.outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r (coefficientPolynomial s.memory source K)*
        NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r (coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval
            (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40400 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,44 ≤ v → f.registers v=s.registers v) := by
  apply NLAPhaseRadialCircleExecution.radialCircleProgram_correct k K source B hk
    (coefficientPolynomial s.memory source K) (NLAExponentialWeightCoefficientProgram.coefficientInput s) r
    (coefficientPolynomial_natDegree s.memory source K hKpos) hBefore s hp hK hS hB hr rfl
  intro i hi;exact (coefficientPolynomial_coeff s.memory source K i hi).symm

theorem radialCircleProgram_words_in_caller (before after : Program) (stop : Instruction)
    (k K source B : ℕ) (hk : 2 ≤ k)
    (r : ℝ) (hKpos : 0<K) (hBefore : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40300=K)
    (hS : s.indices 40301=source) (hB : s.indices 40302=B)
    (hr : s.registers 43=r)
 :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (embedProgram before (radialCircleProgram k) after stop) ticks s=some f ∧ (embedProgram before (radialCircleProgram k) after stop)[f.pc]?=some stop ∧
      ticks ≤ wholeClock k K A ∧
      j<NLAPhaseMultipointProgram.sampleCount (NLAPhaseWeightLayout.outputCount K A) ∧ f.indices 1=j ∧
      f.indices 40101=NLAPhaseWeightLayout.workspaceEnd k K A (B+2*K) ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample
        (NLAPhaseMultipointProgram.mesh (NLAPhaseWeightLayout.outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r (coefficientPolynomial s.memory source K)*
        NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r (coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval
            (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40400 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,44 ≤ v → f.registers v=s.registers v) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨A,e,t,f,j,hA,he,hh,ht,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,hm,hi,hrf⟩:=
    radialCircleProgram_words_correct k K source B hk r hKpos hBefore initial rfl hK hS hB hr
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨A,e,t,relocateState before.length f,j,hA,?_,?_,ht,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,hm,hi,hrf⟩
  · simpa only [hstart] using embedProgram_execute before (radialCircleProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (radialCircleProgram k) after stop f hh

end NLAPhaseRadialCircleWords
