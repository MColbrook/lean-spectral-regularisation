module

public import SpectralRegularisation.Implementation.FastComputedPhaseCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastComputedPhaseRuntime
open DeterministicSpectralRegularisation NLAFastComputedPhaseProgram NLAFastComputedPhaseExecution
open NLAPhaseWeightWords NLAPhaseRadialCircleExecution NLAExponentialWeightCoefficientProgram

def costBound (power Ab A K N Q m n : ℕ) : ℝ :=
  13*(Ab:ℝ)+10+NLAFastWeightedPhaseRuntime.costBound power K A N Q m (2*n)

theorem wholeClock_bound (power Ab eb A K N Q m n : ℕ) (hPower : 0<power) (hAb : Ab=2^eb) :
    ((3*eb+20+NLAFastWeightedPhaseProgram.wholeClock (2^power) K A N Q m (2*n):ℕ):ℝ) ≤ costBound power Ab A K N Q m n := by
  have hb:=NLADyadicWeightBudget.budget_cost_bound eb
  rw [←hAb] at hb
  have hbR : ((3*eb+10:ℕ):ℝ) ≤ 13*(Ab:ℝ) := by exact_mod_cast hb
  have hw:=NLAFastWeightedPhaseRuntime.wholeClock_bound power K A N Q m (2*n) hPower
  unfold costBound
  push_cast at hbR ⊢
  linarith

theorem computedProgram_words_with_rate (power K N Q m n gs ps qs nodes B : ℕ) (hPower : 0<power)
    (hn : 2 ≤ n) (hm : m ≤ n) (hKpos : 0<K) (r : ℝ) (c : ℂ)
    (s : MachineState) (hp : s.pc=0)
    (hK : s.indices 40300=K) (hGS : s.indices 40301=gs) (hB : s.indices 40302=B)
    (hN : s.indices 40400=N) (hQ : s.indices 40401=Q) (hCount : s.indices 40402=m)
    (hPS : s.indices 40404=ps) (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hnWord : s.indices 40500=n) (hr : s.registers 43=r)
    (hClose : ‖coefficientInput s-c‖ ≤ 1/100)
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) :
    ∃ Ab eb A ea ticks f j z, Ab=2^eb ∧ A=2^ea ∧
      execute (computedProgram (2^power)) ticks s=some f ∧ Halted (computedProgram (2^power)) f ∧
      (ticks:ℝ) ≤ costBound power Ab A K N Q m n ∧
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
      (∀ x : ℕ,x<B ∨ NLAFastWeightedPhaseProgram.wholeEnd (2^power) K A N Q m (2*n) B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40520 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ, 51 ≤ v → f.registers v=s.registers v)  := by
  have hk : 2 ≤ (2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ power by omega)
    simpa only [pow_one] using h
  obtain ⟨Ab,eb,A,ea,t,f,j,z,hAb,hA,he,hh,ht,rest⟩:=
    NLAFastComputedPhaseExecution.computedProgram_words_correct (2^power) K N Q m n gs ps qs nodes B hk
      hn hm hKpos r c s hp hK hGS hB hN hQ hCount hPS hQS hNodes hnWord hr hClose
      hGBefore hPBefore hQBefore hNodesBefore
  refine ⟨Ab,eb,A,ea,t,f,j,z,hAb,hA,he,hh,?_,rest⟩
  exact (show (t:ℝ) ≤ (3*eb+20+NLAFastWeightedPhaseProgram.wholeClock (2^power) K A N Q m (2*n):ℕ) by exact_mod_cast ht).trans
    (wholeClock_bound power Ab eb A K N Q m n hPower hAb)

theorem computedProgram_words_with_rate_in_caller (before after : Program) (stop : Instruction) (power K N Q m n gs ps qs nodes B : ℕ) (hPower : 0<power)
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
      execute (embedProgram before (computedProgram (2^power)) after stop) ticks s=some f ∧ (embedProgram before (computedProgram (2^power)) after stop)[f.pc]?=some stop ∧
      (ticks:ℝ) ≤ costBound power Ab A K N Q m n ∧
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
      (∀ x : ℕ,x<B ∨ NLAFastWeightedPhaseProgram.wholeEnd (2^power) K A N Q m (2*n) B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40520 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ, 51 ≤ v → f.registers v=s.registers v)   := by
  have hk : 2 ≤ (2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ power by omega)
    simpa only [pow_one] using h
  obtain ⟨Ab,eb,A,ea,t,f,j,z,hAb,hA,he,hh,ht,rest⟩:=
    NLAFastComputedPhaseExecution.computedProgram_words_in_caller before after stop (2^power) K N Q m n gs ps qs nodes B hk
      hn hm hKpos r c s hp hK hGS hB hN hQ hCount hPS hQS hNodes hnWord hr hClose
      hGBefore hPBefore hQBefore hNodesBefore
  refine ⟨Ab,eb,A,ea,t,f,j,z,hAb,hA,he,hh,?_,rest⟩
  exact (show (t:ℝ) ≤ (3*eb+20+NLAFastWeightedPhaseProgram.wholeClock (2^power) K A N Q m (2*n):ℕ) by exact_mod_cast ht).trans
    (wholeClock_bound power Ab eb A K N Q m n hPower hAb)

end NLAFastComputedPhaseRuntime
