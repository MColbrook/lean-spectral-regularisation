module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicScaleCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicExpCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup NLABrentKungCharacteristicArguments
  NLABrentKungCharacteristicGeometry NLABrentKungTraceExponentialAlgebra NLABrentKungTraceIntegralAlgebra

theorem exp_call (backend : UniformBackend) (radix e source mbase B : ℕ) (hRadix : 2≤radix)
    (p M : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=address backend radix 7)
    (hCache : Cache backend radix e source mbase B initial)
    (hWords : ∀ i<e+1,readComplex initial.memory (integratedBase backend radix e B) i=(tracePrefix e M p).coeff i) :
    ∃ ticks final,execute (characteristicProgram backend radix) ticks initial=some final ∧
      final.pc=address backend radix 9 ∧ ticks≤NLAPolynomialExpExecution.expClock radix (e+1) (e+1)+8 ∧
      Cache backend radix e source mbase B final ∧ final.indices 5018=workspaceEnd backend radix e B ∧
      (∀ i<e+1,readComplex final.memory (reciprocalBase backend radix e B) i=
        (PowerSeries.trunc (e+1) (NLAFormalLogExp.expOf (tracePrefix e M p : PowerSeries ℂ))).coeff i) ∧
      (∀ i<e+1,readComplex final.memory (integratedBase backend radix e B) i=(tracePrefix e M p).coeff i) ∧
      (∀ x,x<reciprocalBase backend radix e B ∨ workspaceEnd backend radix e B≤x →
        final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 7 8 expAssignments initial
  have hArgs : execute (characteristicProgram backend radix) 7 initial=some args :=
    setup_execution backend radix 7 8 expAssignments (by decide) rfl initial hpc
  obtain ⟨h0,h1,h15,h16,h17⟩ := exp_values backend radix e source mbase B initial hCache
  have hMemory : args.memory=initial.memory := prepared_memory _ _ _ _ _ _
  have hBases := bases_ordered backend radix e B
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hN,hOut,hCapacity,hEnd,hMP,hNP,hP,hUpper,
      hOutput,hInputWords,hFrame,hIndices,hReals⟩ :=
    NLAPolynomialExpExecution.rootProgram_correct radix (e+1) (e+1)
      (integratedBase backend radix e B) (reciprocalBase backend radix e B) (expArena backend radix e B) hRadix
      (by rw [integration_end];exact hBases.2.2.1) (reciprocal_end backend radix e B).le
      (Or.inl (integration_end backend radix e B).le) (tracePrefix e M p) (tracePrefix_degree e M p)
      (tracePrefix_constant e M p) {args with pc:=0} rfl h0 h1 h15 h16 h17
      (by simpa only [hMemory] using hWords)
  have hEnd' : result.indices 5018=workspaceEnd backend radix e B := by
    simpa only [max_self,workspaceEnd,capacity] using hEnd
  let final := callResult backend radix 8 9 result
  have hCall : execute (characteristicProgram backend radix) (t+1) args=some final :=
    execute_call backend radix 8 9 (NLAPolynomialExpProgram.rootProgram radix) (by decide) rfl
      args result rfl t hRun hHalt
  have hFull : execute (characteristicProgram backend radix) (7+(t+1)) initial=some final := by
    rw [execute_add,hArgs,Option.bind_some,hCall]
  have hHigh (r : ℕ) (hr : 12000≤r) : final.indices r=initial.indices r :=
    (hIndices r (by omega)).trans (prepared_index backend radix 7 8 r expAssignments initial
      (by simp [expAssignments,NLANaturalIndexCode.destination];omega))
  refine ⟨_,final,hFull,rfl,by omega,hCache.transfer backend radix e source mbase B hHigh,
    hEnd',hOutput,hInputWords,?_,?_,?_⟩
  · intro x hx
    have hOut : x<reciprocalBase backend radix e B ∨ reciprocalBase backend radix e B+2*(e+1)≤x := by
      rw [reciprocal_end]
      omega
    have hWork : x<expArena backend radix e B ∨ workspaceEnd backend radix e B≤x := by omega
    have hMem := hFrame x hOut (by simpa only [max_self,workspaceEnd,capacity] using hWork)
    exact hMem.trans (congrFun hMemory x)
  · intro r hr;exact hHigh r (by omega)
  · intro r hr
    exact (hReals r hr).trans (congrFun (prepared_registers backend radix 7 8 expAssignments initial) r)

end NLABrentKungCharacteristicExpCall
