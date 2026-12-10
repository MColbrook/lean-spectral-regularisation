module

public import SpectralRegularisation.Implementation.FastComputedPhaseExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastComputedPhaseExecution
open DeterministicSpectralRegularisation NLAFastComputedPhaseProgram NLAFastComputedPhaseSetup
open NLAPhaseWeightWords NLAPhaseRadialCircleExecution NLAExponentialWeightCoefficientProgram

theorem computedProgram_words_in_caller (before after : Program) (stop : Instruction) (k K N Q m n gs ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (hn : 2 ≤ n) (hm : m ≤ n) (hKpos : 0<K) (r : ℝ) (c : ℂ)
    (s : MachineState) (hp : s.pc=before.length)
    (hK : s.indices 40300=K) (hGS : s.indices 40301=gs) (hB : s.indices 40302=B)
    (hN : s.indices 40400=N) (hQ : s.indices 40401=Q) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r)
    (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) :
    ∃ Ab eb A ea ticks f j z, Ab=2^eb ∧ A=2^ea ∧
      execute (embedProgram before (computedProgram k) after stop) ticks s=some f ∧ (embedProgram before (computedProgram k) after stop)[f.pc]?=some stop ∧
      ticks ≤ 3*eb+20+NLAFastWeightedPhaseProgram.wholeClock k K A N Q m (2*n) ∧
      f.indices 1=j ∧ j ≤ 2*n ∧ f.indices 40519=Ab ∧ f.indices 40515=degreeBudget K Ab ∧
      1 ≤ Ab ∧ NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ≤ (Ab:ℝ) ∧
      (Ab:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget (coefficientInput s) ∧ A ≤ 2*Ab ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*z ∧
      (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+1/(500*(degreeBudget K Ab:ℝ))) ∧
      (∀ w : ℂ, ‖w‖=1 → (9/10:ℝ)*
        ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)).eval w*Complex.exp ((-c)*w)‖ ≤ ‖(radialPolynomial r (coefficientPolynomial s.memory gs K)).eval z*Complex.exp ((-c)*z)‖) ∧
      (∀ i<m, ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/
          (10*NLAWeightedPhaseTrials.weightedDenominator n (degreeBudget K Ab)) ≤ ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-
          (⟨f.registers 4,f.registers 5⟩:ℂ)*(coefficientPolynomial s.memory qs Q).eval
            (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ NLAFastWeightedPhaseProgram.wholeEnd k K A N Q m (2*n) B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40520 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ, 51 ≤ v → f.registers v=s.registers v)  := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨Ab,eb,A,ea,t,f,j,z,hAb,hA,he,hh,rest⟩:=
    computedProgram_words_correct k K N Q m n gs ps qs nodes B hk hn hm hKpos r c initial rfl
      hK hGS hB hN hQ hCount hPS hQS hNodes hnWord hr hClose hGBefore hPBefore hQBefore hNodesBefore
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨Ab,eb,A,ea,t,relocateState before.length f,j,z,hAb,hA,?_,?_,rest⟩
  · simpa only [hstart] using embedProgram_execute before (computedProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (computedProgram k) after stop f hh

end NLAFastComputedPhaseExecution
