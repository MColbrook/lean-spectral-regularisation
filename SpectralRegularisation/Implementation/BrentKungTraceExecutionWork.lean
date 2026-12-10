module

public import SpectralRegularisation.Implementation.BrentKungTraceArgumentsWork
public import SpectralRegularisation.Implementation.BrentKungTraceFamilyCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram NLABrentKungTraceSetup NLABrentKungTraceGeometry NLABrentKungTraceArguments

/-- Actual raw representative/modulus input to the contiguous ordered power
traces. Both coefficient tables and the matrix product are executed internally. -/
theorem traceProgram_correct (backend : UniformBackend) (radix e source mbase B : ℕ)
    (hRadix : 2≤radix) (he : 0<e) (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (traceProgram backend radix) ticks initial=some final ∧
      Halted (traceProgram backend radix) final ∧ final.pc=address backend radix 5 ∧
      (ticks:ℝ)≤traceClock backend radix e ∧
      e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e ∧
      NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e ∧
      final.indices 0=e ∧ final.indices 1=NLABrentKungPowerFamiliesProgram.side e ∧
      final.indices 16=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      final.indices 17=workspaceEnd backend radix e B ∧
      (∀ i≤e,readComplex final.memory (NLABrentKungPowerFamiliesProgram.workBase e B) i=
        NLABrentKungTraceFunctional.traceFunctional M (p^i)) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd backend radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,11052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨tf,family,hFamilyRun,hFamilyPc,hFamilyClock,hRawInputs,hStrict,hUpper,hK,hTranspose,hLaurent,
      hOutput,hArena,hTWords,hLWords,hP,hModulusWords,hFamilyMemory,hFamilyIndices,hFamilyReals⟩ :=
    NLABrentKungTraceFamilyCall.family_prefix backend radix e source mbase B hRadix he hSource hModulus
      p M hM hDegree hp initial hpc hInput hPWords hMWords
  let args := prepared backend radix 2 3 matrixAssignments family
  have hArgs : execute (traceProgram backend radix) 13 family=some args :=
    setup_execution backend radix 2 3 matrixAssignments (by decide) rfl family hFamilyPc
  have hArgsMemory : args.memory=family.memory := prepared_memory _ _ _ _ _ _
  obtain ⟨hCache,h0,h1,h15,h16,h17,h18⟩ :=
    matrix_values backend radix e source mbase B family hRawInputs hK hTranspose hLaurent hOutput hArena
  have hSide := NLABrentKungPowerFamiliesGeometry.side_positive e
  have hOutEnd := output_span_le_arena radix e B he hUpper
  obtain ⟨tm,result,hRun,hHalt,hPc,hClock,hProduct,hMK,hME,hReturned,hEnd,hMemory,hIndices,hReals⟩ :=
    NLABrentKungBlockExecution.rootProgram_correct backend (NLABrentKungPowerFamiliesProgram.side e) e
      (NLABrentKungPowerFamiliesProgram.laurentBase e B) (NLABrentKungPowerFamiliesProgram.transposeBase e B)
      (NLABrentKungPowerFamiliesProgram.workBase e B) (NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B)
      hSide (left_span_le_arena radix e B) (right_span_le_arena radix e B) hOutEnd
      {args with pc:=0} rfl h0 h1 h15 h16 h17 h18
  let matrixDone := callResult backend radix 3 4 result
  have hMatrixRun : execute (traceProgram backend radix) (tm+1) args=some matrixDone :=
    execute_call backend radix 3 4 (NLABrentKungBlockProgram.rootProgram backend)
      (by decide) rfl args result rfl tm hRun hHalt
  have hDoneCache : Cache radix e source mbase B matrixDone := hCache.transfer radix e source mbase B
    (by intro r hr;exact hIndices r (by omega))
  have hProductFamily : NLAMatrixMemoryRefinement.readMatrix result.memory
      (NLABrentKungPowerFamiliesProgram.workBase e B) (NLABrentKungPowerFamiliesProgram.side e)=
      NLABrentKungBlockMemory.readRect family.memory (NLABrentKungPowerFamiliesProgram.laurentBase e B)
        (NLABrentKungPowerFamiliesProgram.side e) e*
      NLABrentKungBlockMemory.readRect family.memory (NLABrentKungPowerFamiliesProgram.transposeBase e B)
        e (NLABrentKungPowerFamiliesProgram.side e) := by
    simpa only [hArgsMemory] using hProduct
  have hTraces := NLABrentKungTraceMatrixAlgebra.flat_trace_prefix e (NLABrentKungPowerFamiliesProgram.side e)
    (NLABrentKungPowerFamiliesProgram.laurentBase e B) (NLABrentKungPowerFamiliesProgram.transposeBase e B)
    (NLABrentKungPowerFamiliesProgram.workBase e B) he hSide hStrict p M hM hDegree family.memory result.memory
    hLWords hTWords hProductFamily
  let final := prepared backend radix 4 5 returnAssignments matrixDone
  have hReturn : execute (traceProgram backend radix) 7 matrixDone=some final :=
    setup_execution backend radix 4 5 returnAssignments (by decide) rfl matrixDone rfl
  have hFinalMemory : final.memory=result.memory := prepared_memory _ _ _ _ _ _
  obtain ⟨hN,hSideOut,hOut,hWorkspace⟩ := return_values backend radix e source mbase B matrixDone hDoneCache hEnd
  have hFull : execute (traceProgram backend radix) (tf+13+(tm+1)+7) initial=some final := by
    rw [execute_add,execute_add,execute_add,hFamilyRun,Option.bind_some,hArgs,Option.bind_some,
      hMatrixRun,Option.bind_some,hReturn]
  have hArenaEnd := family_arena_le_end backend radix e B
  have hBW := NLABrentKungPowerFamiliesGeometry.workBase_ge e B
  have hWA := NLABrentKungPowerFamiliesGeometry.workspaceEnd_ge radix e B
  have hLow (x : ℕ) (hx : x<B) : final.memory x=family.memory x := by
    exact (congrFun hFinalMemory x).trans ((hMemory x (Or.inl (by omega)) (Or.inl (by omega))).trans
      (congrFun hArgsMemory x))
  refine ⟨_,final,hFull,root_halted backend radix final rfl,rfl,?_,hStrict,hUpper,hN,hSideOut,hOut,hWorkspace,
    ?_,?_,?_,?_,?_,?_⟩
  · have hFamilyClockR : (tf:ℝ)≤(NLABrentKungPowerFamiliesProgram.familiesClock radix e:ℝ)+7 := by
      exact_mod_cast hFamilyClock
    unfold traceClock
    push_cast
    linarith only [hFamilyClockR,hClock]
  · simpa only [hFinalMemory] using hTraces
  · intro i hi
    rw [NLABrentKungPowerFamiliesMemory.readComplex_before source e B i hSource hi hLow]
    exact hP i hi
  · intro i hi
    rw [NLABrentKungPowerFamiliesMemory.readComplex_before mbase (e+1) B i hModulus hi hLow]
    exact hModulusWords i hi
  · intro x hx
    have hMOut : x<NLABrentKungPowerFamiliesProgram.workBase e B ∨
        NLABrentKungPowerFamiliesProgram.workBase e B+2*(NLABrentKungPowerFamiliesProgram.side e*
          NLABrentKungPowerFamiliesProgram.side e)≤x := by rcases hx with hx|hx <;> omega
    have hMWork : x<NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B ∨ workspaceEnd backend radix e B≤x := by
      rcases hx with hx|hx <;> omega
    have hF : x<B ∨ NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B≤x := hx.imp id (by intro h;omega)
    exact (congrFun hFinalMemory x).trans ((hMemory x hMOut hMWork).trans
      ((congrFun hArgsMemory x).trans (hFamilyMemory x hF)))
  · intro r hr
    exact (prepared_index backend radix 4 5 r returnAssignments matrixDone
      (by simp [returnAssignments,destination];omega)).trans ((hIndices r (by omega)).trans
        ((prepared_index backend radix 2 3 r matrixAssignments family
          (by simp [matrixAssignments,destination];omega)).trans (hFamilyIndices r (by omega))))
  · intro r hr
    exact (congrFun (prepared_registers backend radix 4 5 returnAssignments matrixDone) r).trans
      ((hReals r hr).trans ((congrFun (prepared_registers backend radix 2 3 matrixAssignments family) r).trans
        (hFamilyReals r hr)))

end NLABrentKungTraceExecution
