module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicIntegrationCallWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLABrentKungCharacteristicScaleKernel
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup
  NLABrentKungTraceExponentialAlgebra NLABrentKungTraceIntegralAlgebra NLAPolynomialPrefixIntegral

theorem scale_kernel_call (backend : UniformBackend) (radix e source mbase B : ℕ) (p M : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc=address backend radix 6)
    (hCache : Cache backend radix e source mbase B initial)
    (h15 : initial.indices 15=integratedBase backend radix e B) (h16 : initial.indices 16=e+1)
    (hLeading : leadingValue initial=(-1:ℂ))
    (hWords : ∀ i<e+1,readComplex initial.memory (integratedBase backend radix e B) i=
      (integratePrefix e (traceTail e M p)).coeff i) :
    ∃ final,execute (characteristicProgram backend radix) (18*(e+1)+8) initial=some final ∧
      final.pc=address backend radix 7 ∧ Cache backend radix e source mbase B final ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(tracePrefix e M p).coeff i) ∧
      (∀ x,x < integratedBase backend radix e B ∨ reciprocalBase backend radix e B≤x →
        final.memory x=initial.memory x) ∧
      (∀ r,12000≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨result,hRun,hHalt,hPc,hCount,hPointer,hCounter,hScalar,hOutput,hDegree,hRecovery,
      hFrame,hIndices,hReals,hOldN,hOldD⟩ :=
    NLAComplexPolynomialScale.scaleProgram_correct (e+1) (integratedBase backend radix e B)
      (integratePrefix e (traceTail e M p)) (-1) {initial with pc:=0} rfl h15 h16 hLeading
      (Or.inr (by norm_num)) (integratePrefix_degree e _) hWords
  let final := callResult backend radix 6 7 result
  have hScale : execute (characteristicProgram backend radix) (18*(e+1)+8) initial=some final :=
    execute_call backend radix 6 7 NLAComplexPolynomialScale.scaleProgram (by decide) rfl
      initial result hpc (18*(e+1)+7) hRun hHalt
  have hHigh (r : ℕ) (hr : 12000≤r) : final.indices r=initial.indices r := hIndices r (by omega)
  have hPolynomial : NLAComplexPolynomialScale.scaledPolynomial
      (integratePrefix e (traceTail e M p)) (-1)=tracePrefix e M p := by
    rw [tracePrefix_eq_negative_integral]
    simp [NLAComplexPolynomialScale.scaledPolynomial]
  refine ⟨final,hScale,rfl,hCache.transfer backend radix e source mbase B hHigh,?_,?_,hHigh,?_⟩
  · change ∀ i<e+1,readComplex result.memory (integratedBase backend radix e B) i=(tracePrefix e M p).coeff i
    simpa only [hPolynomial] using hOutput
  · intro x hx
    exact hFrame x (by simpa only [reciprocalBase] using hx)
  · intro r hr;exact hReals r (by omega)

end NLABrentKungCharacteristicScaleKernel
