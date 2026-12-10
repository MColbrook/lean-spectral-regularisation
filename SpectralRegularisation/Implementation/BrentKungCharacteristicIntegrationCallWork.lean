module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicTraceCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicIntegrationCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungCharacteristicArguments
  NLABrentKungCharacteristicGeometry NLABrentKungTraceIntegralAlgebra NLAPolynomialPrefixIntegral

theorem readComplex_shift_one (memory : ℕ→ℝ) (base i : ℕ) :
    readComplex memory (base+2) i=readComplex memory base (i+1) := by
  unfold readComplex
  congr 1 <;> congr 1 <;> omega

theorem integration_call (backend : UniformBackend) (radix e source mbase B : ℕ) (he : 0<e)
    (hStrict : e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e)
    (hUpper : NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e)
    (p M : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=address backend radix 2)
    (hInput : Inputs e source mbase B initial)
    (hOut : initial.indices 16=traceBase e B) (hEnd : initial.indices 17=integratedBase backend radix e B)
    (hTraces : ∀ i≤e,readComplex initial.memory (traceBase e B) i=
      NLABrentKungTraceFunctional.traceFunctional M (p^i)) :
    ∃ ticks final,execute (characteristicProgram backend radix) ticks initial=some final ∧
      final.pc=address backend radix 4 ∧ ticks≤14*e+28 ∧
      Cache backend radix e source mbase B final ∧ final.indices 0=e+1 ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=
        (integratePrefix e (traceTail e M p)).coeff i) ∧
      (∀ x,x < integratedBase backend radix e B ∨ reciprocalBase backend radix e B≤x →
        final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 2 3 integrationAssignments initial
  have hArgs : execute (characteristicProgram backend radix) 14 initial=some args :=
    setup_execution backend radix 2 3 integrationAssignments (by decide) rfl initial hpc
  obtain ⟨hCache,h0,h15,h16⟩ := integration_values backend radix e source mbase B initial hInput hOut hEnd
  have hMemory : args.memory=initial.memory := prepared_memory _ _ _ _ _ _
  have hSpan := trace_span_before_integral backend radix e B he hStrict hUpper
  have hWords : ∀ i<e,readComplex args.memory (traceBase e B+2) i=(traceTail e M p).coeff i := by
    intro i hi
    rw [hMemory,readComplex_shift_one,traceTail_coeff e i M p hi]
    exact hTraces (i+1) (by omega)
  obtain ⟨hDegree,t,result,hRun,hHalt,hPc,hClock,hN,hOutput,hFrame,hIndices,hReals⟩ :=
    NLAPolynomialIntegrationProgram.integrationProgram_polynomial_correct e (traceBase e B+2)
      (integratedBase backend radix e B) (traceTail e M p) (Or.inl (by omega))
      {args with pc:=0} rfl h0 h15 h16 hWords
  let final := callResult backend radix 3 4 result
  have hCall : execute (characteristicProgram backend radix) (t+1) args=some final :=
    execute_call backend radix 3 4 NLAPolynomialIntegrationMachine.integrationProgram
      (by decide) rfl args result rfl t hRun hHalt
  have hFull : execute (characteristicProgram backend radix) (14+(t+1)) initial=some final := by
    rw [execute_add,hArgs,Option.bind_some,hCall]
  refine ⟨_,final,hFull,rfl,by omega,?_,hN,hOutput,?_,?_,?_⟩
  · exact hCache.transfer backend radix e source mbase B (by intro r hr;exact hIndices r (by omega))
  · intro x hx
    exact (hFrame x (by simpa only [reciprocalBase] using hx)).trans (congrFun hMemory x)
  · intro r hr
    exact (hIndices r (by omega)).trans (prepared_index backend radix 2 3 r integrationAssignments initial
      (by simp [integrationAssignments,NLANaturalIndexCode.destination];omega))
  · intro r hr
    exact (hReals r (by omega)).trans (congrFun (prepared_registers backend radix 2 3 integrationAssignments initial) r)

end NLABrentKungCharacteristicIntegrationCall
