module

public import SpectralRegularisation.Implementation.PhaseWeightedCircleExecutionWork
public import SpectralRegularisation.Implementation.PhaseWeightWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightedCircleWords
open DeterministicSpectralRegularisation NLAPhaseWeightedCircleProgram NLAPhaseWeightLayout NLAPhaseWeightWords

theorem weightedCircleProgram_words_correct (k K source B : ℕ) (hk : 2 ≤ k)
    (hKpos : 0<K) (hSource : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40000=K)
    (hS : s.indices 40001=source) (hB : s.indices 40002=B)
 :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (weightedCircleProgram k) ticks s=some f ∧ Halted (weightedCircleProgram k) f ∧
      f.pc=(beforePhase k).length+(NLAPhaseMultipointProgram.address k 8+6) ∧
      ticks ≤ wholeClock k K A ∧ j<NLAPhaseMultipointProgram.sampleCount (outputCount K A) ∧
      f.indices 1=j ∧ f.indices 40101=workspaceEnd k K A B ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=
        NLACayleyGridMachine.flatSample (NLAPhaseMultipointProgram.mesh (outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖((coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) ''
        Metric.sphere 0 1) ≤ ‖((coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval
          (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ,40200 ≤ i  →  f.indices i=s.indices i) ∧
      (∀ r : ℕ,42 ≤ r  →  f.registers r=s.registers r) := by
  apply NLAPhaseWeightedCircleExecution.weightedCircleProgram_correct k K source B hk
    (coefficientPolynomial s.memory source K) (NLAExponentialWeightCoefficientProgram.coefficientInput s)
    (coefficientPolynomial_natDegree s.memory source K hKpos) hSource s hp hK hS hB rfl
  intro i hi
  exact (coefficientPolynomial_coeff s.memory source K i hi).symm

theorem weightedCircleProgram_words_in_caller (before after : Program) (stop : Instruction)
    (k K source B : ℕ) (hk : 2 ≤ k)
    (hKpos : 0<K) (hSource : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40000=K)
    (hS : s.indices 40001=source) (hB : s.indices 40002=B)
 :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (embedProgram before (weightedCircleProgram k) after stop) ticks s=some f ∧ (embedProgram before (weightedCircleProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(beforePhase k).length+(NLAPhaseMultipointProgram.address k 8+6) ∧
      ticks ≤ wholeClock k K A ∧ j<NLAPhaseMultipointProgram.sampleCount (outputCount K A) ∧
      f.indices 1=j ∧ f.indices 40101=workspaceEnd k K A B ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=
        NLACayleyGridMachine.flatSample (NLAPhaseMultipointProgram.mesh (outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖((coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) ''
        Metric.sphere 0 1) ≤ ‖((coefficientPolynomial s.memory source K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval
          (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ,40200 ≤ i  →  f.indices i=s.indices i) ∧
      (∀ r : ℕ,42 ≤ r  →  f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨A,e,t,f,j,hA,he,hh,hpf,ht,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,hm,hi,hr⟩:=
    weightedCircleProgram_words_correct k K source B hk hKpos hSource initial rfl hK hS hB
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨A,e,t,relocateState before.length f,j,hA,?_,?_,?_,ht,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,hm,hi,hr⟩
  · simpa only [hstart] using embedProgram_execute before (weightedCircleProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (weightedCircleProgram k) after stop f hh
  · simp [relocateState,hpf,Nat.add_assoc]

end NLAPhaseWeightedCircleWords
