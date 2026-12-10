module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicFactorization
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungTraceExponentialAlgebra

theorem characteristicProgram_root_product (backend : UniformBackend) (radix e source mbase B : ℕ)
    (hRadix : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e:WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ roots : Fin e → ℂ, M=NLABrentKungTraceFunctional.rootPolynomial roots ∧
    ∃ ticks final,execute (characteristicProgram backend radix) ticks initial=some final ∧
      Halted (characteristicProgram backend radix) final ∧ final.pc=address backend radix 12 ∧
      (ticks:ℝ)≤characteristicClock backend radix e ∧ final.indices 0=e+1 ∧
      final.indices 16=integratedBase backend radix e B ∧ final.indices 17=workspaceEnd backend radix e B ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(NLABrentKungTraceFunctional.rootPolynomial (fun j => p.eval (roots j))).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨roots,hRoots⟩ := NLARootConfiguration.exists_monic_root_factorization M hM hDegree
  have hMRoot : M=NLABrentKungTraceFunctional.rootPolynomial roots := hRoots
  have hProduct : characteristicFromTraces e M p=
      NLABrentKungTraceFunctional.rootPolynomial (fun j => p.eval (roots j)) := by
    rw [hMRoot]
    exact characteristicFromTraces_factorization roots p
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hN,hOut,hEnd,hWords,hRest⟩ :=
    NLABrentKungCharacteristicExecution.characteristicProgram_correct backend radix e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp initial hpc hInput hPWords hMWords
  refine ⟨roots,hMRoot,ticks,final,hRun,hHalt,hPc,hClock,hN,hOut,hEnd,?_,hRest⟩
  simpa only [hProduct] using hWords

end NLABrentKungCharacteristicFactorization
