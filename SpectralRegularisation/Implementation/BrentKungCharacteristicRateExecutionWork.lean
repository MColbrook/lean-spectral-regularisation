module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungCharacteristicFactorizationWork
public import SpectralRegularisation.Implementation.BrentKungCharacteristicCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicRateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungTraceExponentialAlgebra
  NLABrentKungCharacteristicRuntime

theorem characteristicProgram_with_rate (backend : UniformBackend) (e source mbase B : ℕ)
    (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e:WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (characteristicProgram backend (2^7)) ticks initial=some final ∧
      Halted (characteristicProgram backend (2^7)) final ∧ final.pc=address backend (2^7) 12 ∧
      (ticks:ℝ)≤clockConstant backend*((Nat.clog 2 (e+1):ℝ)+2)^2*((e+1:ℕ):ℝ)^NLABrentKungBlockRuntime.projectionExponent backend ∧ final.indices 0=e+1 ∧
      final.indices 16=integratedBase backend (2^7) e B ∧ final.indices 17=workspaceEnd backend (2^7) e B ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend (2^7) e B) i=(characteristicFromTraces e M p).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend (2^7) e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hRest⟩ :=
    NLABrentKungCharacteristicExecution.characteristicProgram_correct backend (2^7) e source mbase B (by decide) he
      hSource hModulus p M hM hDegree hp initial hpc hInput hPWords hMWords
  exact ⟨ticks,final,hRun,hHalt,hPc,hClock.trans (characteristicClock_bound backend e he),hRest⟩

end NLABrentKungCharacteristicRateExecution
