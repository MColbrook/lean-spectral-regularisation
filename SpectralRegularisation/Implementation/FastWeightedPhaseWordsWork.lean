module

public import SpectralRegularisation.Implementation.FastWeightedPhaseExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseWords
open DeterministicSpectralRegularisation NLAFastWeightedPhaseProgram NLAPhaseRadialCircleExecution NLAPhaseWeightWords

theorem phaseProgram_words_correct (k K N Q m M gs ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (r D : ℝ) (hKpos : 0<K)
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40300=K) (hGS : s.indices 40301=gs)
    (hB : s.indices 40302=B) (hN : s.indices 40400=N) (hQ : s.indices 40401=Q)
    (hm : s.indices 40402=m) (hM : s.indices 40403=M) (hPS : s.indices 40404=ps)
    (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hRadius : s.registers 43=r) (hDWord : s.registers 44=D)
 :
    ∃ A exponent ticks f j z0,A=2^exponent ∧
      execute (phaseProgram k) ticks s=some f ∧ Halted (phaseProgram k) f ∧
      ticks ≤ wholeClock k K A N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      z0=(⟨f.registers 46,f.registers 47⟩:ℂ) ∧ ‖z0‖=1 ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*NLAPhaseTrialResult.trialValue z0 D j ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r (coefficientPolynomial s.memory gs K)*
        NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z0‖ ∧
      (∀ i<m,‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/(10*D) ≤
        ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*(coefficientPolynomial s.memory qs Q).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40500 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,51 ≤ v → f.registers v=s.registers v) := by
  apply NLAFastWeightedPhaseExecution.phaseProgram_correct k K N Q m M gs ps qs nodes B hk
    (coefficientPolynomial s.memory gs K) (coefficientPolynomial s.memory ps N)
    (coefficientPolynomial s.memory qs Q) (fun i=>NLAPolynomialDegree.readComplex s.memory nodes i)
    (NLAExponentialWeightCoefficientProgram.coefficientInput s) r D
    (coefficientPolynomial_natDegree s.memory gs K hKpos) (coefficientPolynomial_degree s.memory ps N)
    (coefficientPolynomial_degree s.memory qs Q) hGBefore hPBefore hQBefore hNodesBefore hD hSpacing hCount
    s hp hK hGS hB hN hQ hm hM hPS hQS hNodes hRadius hDWord rfl
  · intro i hi;exact (coefficientPolynomial_coeff s.memory gs K i hi).symm
  · intro i hi;exact (coefficientPolynomial_coeff s.memory ps N i hi).symm
  · intro i hi;exact (coefficientPolynomial_coeff s.memory qs Q i hi).symm
  · intro i hi;rfl

theorem phaseProgram_words_in_caller (before after : Program) (stop : Instruction)
    (k K N Q m M gs ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (r D : ℝ) (hKpos : 0<K)
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40300=K) (hGS : s.indices 40301=gs)
    (hB : s.indices 40302=B) (hN : s.indices 40400=N) (hQ : s.indices 40401=Q)
    (hm : s.indices 40402=m) (hM : s.indices 40403=M) (hPS : s.indices 40404=ps)
    (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hRadius : s.registers 43=r) (hDWord : s.registers 44=D)
 :
    ∃ A exponent ticks f j z0,A=2^exponent ∧
      execute (embedProgram before (phaseProgram k) after stop) ticks s=some f ∧ (embedProgram before (phaseProgram k) after stop)[f.pc]?=some stop ∧
      ticks ≤ wholeClock k K A N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      z0=(⟨f.registers 46,f.registers 47⟩:ℂ) ∧ ‖z0‖=1 ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*NLAPhaseTrialResult.trialValue z0 D j ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r (coefficientPolynomial s.memory gs K)*
        NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)*NLAExponentialWeightApproximation.weightPolynomial (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).eval z0‖ ∧
      (∀ i<m,‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/(10*D) ≤
        ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*(coefficientPolynomial s.memory qs Q).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40500 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,51 ≤ v → f.registers v=s.registers v) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨A,e,t,f,j,z0,hA,he,hh,ht,hj,hjM,hSaved,hnorm,hPhysical,hnear,hpasses,hPos,hLow,hUp,hmf,hif,hrf⟩:=
    phaseProgram_words_correct k K N Q m M gs ps qs nodes B hk r D hKpos
      hGBefore hPBefore hQBefore hNodesBefore hD hSpacing hCount initial rfl
      hK hGS hB hN hQ hm hM hPS hQS hNodes hRadius hDWord
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨A,e,t,relocateState before.length f,j,z0,hA,?_,?_,ht,hj,hjM,hSaved,hnorm,hPhysical,hnear,hpasses,hPos,hLow,hUp,hmf,hif,hrf⟩
  · simpa only [hstart] using embedProgram_execute before (phaseProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (phaseProgram k) after stop f hh

end NLAFastWeightedPhaseWords
