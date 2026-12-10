module

public import SpectralRegularisation.Implementation.BrentKungTraceSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceFamilyCall
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram NLABrentKungTraceSetup

theorem family_prefix (backend : UniformBackend) (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs e source mbase B initial)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (traceProgram backend radix) ticks initial=some final ∧
      final.pc=address backend radix 2 ∧ ticks≤NLABrentKungPowerFamiliesProgram.familiesClock radix e+7 ∧
      Inputs e source mbase B final ∧
      e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e ∧
      NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e ∧
      final.indices 1=NLABrentKungPowerFamiliesProgram.side e ∧
      final.indices 16=NLABrentKungPowerFamiliesProgram.transposeBase e B ∧
      final.indices 17=NLABrentKungPowerFamiliesProgram.laurentBase e B ∧
      final.indices 18=NLABrentKungPowerFamiliesProgram.workBase e B ∧
      final.indices 19=NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B ∧
      (∀ i<e,∀ a<NLABrentKungPowerFamiliesProgram.side e,readComplex final.memory
        (NLABrentKungPowerFamiliesProgram.transposeBase e B) (NLABrentKungPowerFamiliesProgram.side e*i+a)=
        (NLABrentKungPowerTableAlgebra.powerResidue M p a).coeff i) ∧
      (∀ j<NLABrentKungPowerFamiliesProgram.side e,∀ i<e,readComplex final.memory
        (NLABrentKungLaurentTableData.rowBase e (NLABrentKungPowerFamiliesProgram.laurentBase e B) j) i=
        (NLABrentKungLaurentTableData.rowPolynomial e
          (NLABrentKungPowerTableAlgebra.powerResidue M
            (NLABrentKungPowerTableAlgebra.powerResidue M p (NLABrentKungPowerFamiliesProgram.side e)) j) M).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,10052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  let args := prepared backend radix 0 1 familyAssignments initial
  have hArgs : execute (traceProgram backend radix) 6 initial=some args :=
    setup_execution backend radix 0 1 familyAssignments (by decide) rfl initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  obtain ⟨h0,h1,h2,h3⟩ := family_values backend radix e source mbase B initial hInput
  have hMemory : args.memory=initial.memory := prepared_memory _ _ _ _ _ _
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hStrict,hUpper,hN,hK,hBaby,hTranspose,hLaurent,hWork,hEnd,
      hTWords,hLWords,hP,hModulusWords,hFrame,hIndices,hReals⟩ :=
    NLABrentKungPowerFamiliesExecution.familiesProgram_correct radix e source mbase B hRadix he
      hSource hModulus p M hM hDegree hp {args with pc:=0} rfl h0 h1 h2 h3
      (by simpa only [hMemory] using hPWords) (by simpa only [hMemory] using hMWords)
  let final := callResult backend radix 1 2 result
  have hCall : execute (traceProgram backend radix) (t+1) args=some final :=
    execute_call backend radix 1 2 (NLABrentKungPowerFamiliesProgram.familiesProgram radix)
      (by decide) rfl args result rfl t hRun hHalt
  have hFull : execute (traceProgram backend radix) (6+(t+1)) initial=some final := by
    rw [execute_add,hArgs,Option.bind_some,hCall]
  have hHigh (r : ℕ) (hr : 10052≤r) : final.indices r=initial.indices r :=
    (hIndices r hr).trans (prepared_index backend radix 0 1 r familyAssignments initial
      (by simp [familyAssignments,destination];omega))
  refine ⟨_,final,hFull,rfl,by omega,?_,hStrict,hUpper,hK,hTranspose,hLaurent,hWork,hEnd,
    hTWords,hLWords,hP,hModulusWords,?_,hHigh,?_⟩
  · exact hInput.transfer e source mbase B (by intro r hr;exact hHigh r (by omega))
  · intro x hx;exact (hFrame x hx).trans (congrFun hMemory x)
  · intro r hr;exact (hReals r hr).trans (congrFun (prepared_registers backend radix 0 1 familyAssignments initial) r)

end NLABrentKungTraceFamilyCall
