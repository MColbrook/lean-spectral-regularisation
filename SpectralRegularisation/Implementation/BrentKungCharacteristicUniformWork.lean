module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicRateExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicUniform
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungTraceExponentialAlgebra
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup

/-- One fixed program, rational matrix scheme, and exponent are selected before
all runtime degrees and ordinary coefficient arrays. The checked exact-rank
existence theorem supplies the scheme; no numerical radix/rank is asserted.
The raw representative is input here: constructing f/v modulo M is separate.
The output includes every characteristic-product coefficient through degree e;
the full trace/integration/exponential/reversal pipeline is executed. -/
theorem exists_fixed_characteristic_program :
    ∃ backend : UniformBackend, ∃ program : Program, ∃ γ C : ℝ,
      program=characteristicProgram backend (2^7) ∧
      (backend.rank:ℝ)<(backend.radix:ℝ)^backend.exponent ∧
      (5/3:ℝ)≤γ ∧ γ<(169/100:ℝ) ∧ 0<C ∧
      ∀ (e source mbase B : ℕ) (p M : Polynomial ℂ) (initial : MachineState),
        0<e → source+2*e≤B → mbase+2*(e+1)≤B →
        M.Monic → M.natDegree=e → p.degree<(e : WithBot ℕ) →
        initial.pc=0 → Inputs e source mbase B initial →
        (∀ i<e,readComplex initial.memory source i=p.coeff i) →
        (∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) →
        ∃ ticks final,execute program ticks initial=some final ∧
          Halted program final ∧ final.pc=address backend (2^7) 12 ∧
          (ticks:ℝ)≤C*((Nat.clog 2 (e+1):ℝ)+2)^2*((e+1:ℕ):ℝ)^γ ∧
          final.indices 0=e+1 ∧
          final.indices 16=integratedBase backend (2^7) e B ∧
          final.indices 17=workspaceEnd backend (2^7) e B ∧
          (∀ i<e+1,readComplex final.memory (integratedBase backend (2^7) e B) i=(characteristicFromTraces e M p).coeff i) ∧
          (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
          (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
          (∀ x,x<B ∨ workspaceEnd backend (2^7) e B≤x → final.memory x=initial.memory x) ∧
          (∀ r,12052≤r → final.indices r=initial.indices r) ∧
          (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨backend,hRankGap⟩ := NLABrentKungTraceBackend.exists_backend_with_rank_gap
  have hExponent := NLABrentKungBlockRuntime.projectionExponent_bounds backend
  refine ⟨backend,characteristicProgram backend (2^7),NLABrentKungBlockRuntime.projectionExponent backend,
    NLABrentKungCharacteristicRuntime.clockConstant backend,rfl,hRankGap,hExponent.1,hExponent.2,
    NLABrentKungCharacteristicRuntime.clockConstant_positive backend,?_⟩
  intro e source mbase B p M initial he hSource hModulus hM hDegree hp hpc hInput hPWords hMWords
  exact NLABrentKungCharacteristicRateExecution.characteristicProgram_with_rate backend e source mbase B he hSource hModulus
    p M hM hDegree hp initial hpc hInput hPWords hMWords

end NLABrentKungCharacteristicUniform
