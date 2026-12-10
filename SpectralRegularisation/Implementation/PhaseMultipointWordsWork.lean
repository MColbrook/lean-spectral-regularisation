module

public import SpectralRegularisation.Implementation.PhaseMultipointCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointWords
open DeterministicSpectralRegularisation NLAPhaseMultipointProgram NLAPhaseMultipointExecution NLAPhaseMultipointCaller

def coefficientPolynomial (memory : ℕ → ℝ) (psrc N : ℕ) : Polynomial ℂ :=
  Polynomial.ofFn N (fun i=>NLAPolynomialDegree.readComplex memory psrc i.val)

theorem coefficientPolynomial_degree (memory : ℕ → ℝ) (psrc N : ℕ) :
    (coefficientPolynomial memory psrc N).degree<(N:WithBot ℕ) :=
  Polynomial.ofFn_degree_lt _

theorem coefficientPolynomial_coeff (memory : ℕ → ℝ) (psrc N i : ℕ) (hi : i<N) :
    (coefficientPolynomial memory psrc N).coeff i=NLAPolynomialDegree.readComplex memory psrc i :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

theorem phaseProgram_words_in_caller (before after : Program) (stop : Instruction)
    (k N psrc B : ℕ) (hk : 2≤k) (hN : 0<N) (radius : ℝ) (hRadius : 0<radius)
    (hBefore : psrc+2*N≤B) (s : MachineState) (hp : s.pc=before.length)
    (hCount : s.indices 0=N) (hP : s.indices 15=psrc) (hB : s.indices 17=B)
    (hWord : s.registers 40=radius) :
    ∃ ticks f j,execute (embedProgram before (phaseProgram k) after stop) ticks s=some f ∧
      (embedProgram before (phaseProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address k 8+6) ∧ ticks≤phaseClock k N ∧ j<sampleCount N ∧ f.indices 1=j ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=radius ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(coefficientPolynomial s.memory psrc N).eval z‖) '' Metric.sphere 0 radius)≤
        ‖(coefficientPolynomial s.memory psrc N).eval (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      (∀ z : ℕ, z<B ∨ phaseEnd k N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  apply phaseProgram_in_caller before after stop k N psrc B hk hN radius hRadius
    (coefficientPolynomial s.memory psrc N) (coefficientPolynomial_degree s.memory psrc N)
    hBefore s hp hCount hP hB hWord
  intro i hi
  exact (coefficientPolynomial_coeff s.memory psrc N i hi).symm

end NLAPhaseMultipointWords
