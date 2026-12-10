module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicScalePrefixWork
public import SpectralRegularisation.Implementation.BrentKungCharacteristicScaleKernelWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicScaleCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup
  NLABrentKungTraceExponentialAlgebra NLABrentKungTraceIntegralAlgebra NLAPolynomialPrefixIntegral

theorem scale_call (backend : UniformBackend) (radix e source mbase B : ℕ) (p M : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc=address backend radix 4)
    (hCache : Cache backend radix e source mbase B initial)
    (hWords : ∀ i<e+1,readComplex initial.memory (integratedBase backend radix e B) i=
      (integratePrefix e (traceTail e M p)).coeff i) :
    ∃ final,execute (characteristicProgram backend radix) (18*(e+1)+15) initial=some final ∧
      final.pc=address backend radix 7 ∧ Cache backend radix e source mbase B final ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(tracePrefix e M p).coeff i) ∧
      (∀ x,x < integratedBase backend radix e B ∨ reciprocalBase backend radix e B≤x →
        final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ready,hReady,hReadyPc,hReadyCache,h15,h16,hLeading,hMemory,hIndices,hReals⟩ :=
    NLABrentKungCharacteristicScalePrefix.scalar_prefix backend radix e source mbase B initial hpc hCache
  obtain ⟨final,hRun,hFinalPc,hFinalCache,hOutput,hFrame,hHigh,hRealFrame⟩ :=
    NLABrentKungCharacteristicScaleKernel.scale_kernel_call backend radix e source mbase B p M ready
      hReadyPc hReadyCache h15 h16 hLeading (by simpa only [hMemory] using hWords)
  have hFull : execute (characteristicProgram backend radix) (18*(e+1)+15) initial=some final := by
    rw [show 18*(e+1)+15=7+(18*(e+1)+8) by omega,execute_add,hReady,Option.bind_some,hRun]
  refine ⟨final,hFull,hFinalPc,hFinalCache,hOutput,?_,?_,?_⟩
  · intro x hx;exact (hFrame x hx).trans (congrFun hMemory x)
  · intro r hr;exact (hHigh r (by omega)).trans (hIndices r (by omega))
  · intro r hr;exact (hRealFrame r hr).trans (hReals r hr)

end NLABrentKungCharacteristicScaleCall
