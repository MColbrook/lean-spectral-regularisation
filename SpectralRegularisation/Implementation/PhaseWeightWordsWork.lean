module

public import SpectralRegularisation.Implementation.PhaseWeightCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightWords
open DeterministicSpectralRegularisation NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightExecution NLAPhaseWeightCaller

def coefficientPolynomial (memory : ℕ → ℝ) (source K : ℕ) : Polynomial ℂ :=
  Polynomial.ofFn K (fun i=>NLAPolynomialDegree.readComplex memory source i.val)

theorem coefficientPolynomial_degree (memory : ℕ → ℝ) (source K : ℕ) :
    (coefficientPolynomial memory source K).degree<(K:WithBot ℕ) := Polynomial.ofFn_degree_lt _

theorem coefficientPolynomial_natDegree (memory : ℕ → ℝ) (source K : ℕ) (hK : 0<K) :
    (coefficientPolynomial memory source K).natDegree<K := by
  let g:=coefficientPolynomial memory source K
  have hg : g.degree<(K:WithBot ℕ) := coefficientPolynomial_degree memory source K
  change g.natDegree<K
  by_cases hz : g=0
  · simpa [hz] using hK
  · by_contra hn
    have hle : K≤g.natDegree := by omega
    have hc : g.coeff g.natDegree=0 := (Polynomial.degree_lt_iff_coeff_zero g K).mp hg g.natDegree hle
    have hl : g.leadingCoeff=0 := by simpa only [Polynomial.coeff_natDegree] using hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hl

theorem coefficientPolynomial_coeff (memory : ℕ → ℝ) (source K i : ℕ) (hi : i<K) :
    (coefficientPolynomial memory source K).coeff i=NLAPolynomialDegree.readComplex memory source i :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem weightProgram_words_in_caller (before after : Program) (stop : Instruction)
    (radix K source B : ℕ) (hk : 2 ≤ radix) (hKpos : 0<K) (hSource : source+2*K≤B)
    (s : MachineState) (hp : s.pc=before.length) (hK : s.indices 40000=K)
    (hS : s.indices 40001=source) (hB : s.indices 40002=B) :
    ∃ A exponent ticks f,A=2^exponent ∧
      execute (embedProgram before (weightProgram radix) after stop) ticks s=some f ∧
      (embedProgram before (weightProgram radix) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address radix 8+4) ∧ ticks≤weightClock radix K A ∧
      f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd radix K A B ∧ f.indices 19=A ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget
        (NLAExponentialWeightCoefficientProgram.coefficientInput s)≤(A:ℝ) ∧
      (A:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (NLAExponentialWeightCoefficientProgram.coefficientInput s) ∧
      (∀ i : ℕ, i<outputCount K A → NLAPolynomialDegree.readComplex f.memory (productBase K A B) i=
        (coefficientPolynomial s.memory source K*NLAExponentialWeightApproximation.weightPolynomial
          (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).coeff i) ∧
      (coefficientPolynomial s.memory source K*NLAExponentialWeightApproximation.weightPolynomial
        (NLAExponentialWeightCoefficientProgram.coefficientInput s) (64*A)).degree<(outputCount K A:WithBot ℕ) ∧
      (∀ x : ℕ, x<B ∨ workspaceEnd radix K A B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 42 ≤ r → f.registers r=s.registers r) := by
  apply weightProgram_in_caller before after stop radix K source B hk (coefficientPolynomial s.memory source K)
    (NLAExponentialWeightCoefficientProgram.coefficientInput s) (coefficientPolynomial_natDegree s.memory source K hKpos)
    hSource s hp hK hS hB rfl
  intro i hi
  exact (coefficientPolynomial_coeff s.memory source K i hi).symm

end NLAPhaseWeightWords
