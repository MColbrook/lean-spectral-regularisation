module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicArgumentsWork
public import SpectralRegularisation.Implementation.BrentKungCharacteristicGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicTraceCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram NLABrentKungCharacteristicSetup

theorem trace_prefix (backend : UniformBackend) (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (characteristicProgram backend radix) ticks initial=some final ∧
      final.pc=address backend radix 2 ∧ (ticks:ℝ)≤NLABrentKungTraceProgram.traceClock backend radix e+7 ∧
      Inputs e source mbase B final ∧
      e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e ∧
      NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e ∧
      final.indices 16=traceBase e B ∧ final.indices 17=integratedBase backend radix e B ∧
      (∀ i≤e,readComplex final.memory (traceBase e B) i=NLABrentKungTraceFunctional.traceFunctional M (p^i)) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ integratedBase backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,12052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 0 1 traceAssignments initial
  have hArgs : execute (characteristicProgram backend radix) 6 initial=some args :=
    setup_execution backend radix 0 1 traceAssignments (by decide) rfl initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hTraceInput := trace_values backend radix e source mbase B initial hInput
  have hMemory : args.memory=initial.memory := prepared_memory _ _ _ _ _ _
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hStrict,hUpper,hN,hK,hOut,hEnd,
      hTraces,hP,hModulusWords,hFrame,hIndices,hReals⟩ :=
    NLABrentKungTraceExecution.traceProgram_correct backend radix e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp {args with pc:=0} rfl
      ⟨hTraceInput.degree,hTraceInput.sourceBase,hTraceInput.modulusBase,hTraceInput.workspace⟩
      (by simpa only [hMemory] using hPWords) (by simpa only [hMemory] using hMWords)
  let final := callResult backend radix 1 2 result
  have hCall : execute (characteristicProgram backend radix) (t+1) args=some final :=
    execute_call backend radix 1 2 (NLABrentKungTraceProgram.traceProgram backend radix)
      (by decide) rfl args result rfl t hRun hHalt
  have hFull : execute (characteristicProgram backend radix) (6+(t+1)) initial=some final := by
    rw [execute_add,hArgs,Option.bind_some,hCall]
  have hHigh (r : ℕ) (hr : 11052≤r) : final.indices r=initial.indices r :=
    (hIndices r hr).trans (prepared_index backend radix 0 1 r traceAssignments initial
      (by simp [traceAssignments,destination];omega))
  refine ⟨_,final,hFull,rfl,?_,?_,hStrict,hUpper,hOut,hEnd,hTraces,hP,hModulusWords,?_,?_,?_⟩
  · push_cast
    linarith
  · exact hInput.transfer e source mbase B (by intro r hr;exact hHigh r (by omega))
  · intro x hx;exact (hFrame x hx).trans (congrFun hMemory x)
  · intro r hr;exact hHigh r (by omega)
  · intro r hr;exact (hReals r hr).trans (congrFun (prepared_registers backend radix 0 1 traceAssignments initial) r)

end NLABrentKungCharacteristicTraceCall
