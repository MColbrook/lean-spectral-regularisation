module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsABIWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork

@[expose] public section

/-! Actual charged width-one matrix-vector call, with ordinary source words
and preserved caller invariants. Existing dot/product proof credit is zero. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem product_stage {initial current : MachineState} (h : Persistent initial current)
    (matrixSlot vectorSlot outputSlot : ℕ)
    (hm : 110000 ≤ matrixSlot) (hv : 110000 ≤ vectorSlot) (ho : 110000 ≤ outputSlot)
    (hMatrix : current.indices matrixSlot+2*(initial.indices 0*initial.indices 0) ≤ current.indices outputSlot)
    (hVector : current.indices vectorSlot+2*initial.indices 0 ≤ current.indices outputSlot)
    (hLower : initial.indices 31 ≤ current.indices outputSlot)
    (hUpper : current.indices outputSlot+2*initial.indices 0 ≤ memoryEnd initial) :
    ∃ final,ChainExecution [program (productSetup matrixSlot vectorSlot outputSlot),
        NLAOrdinaryRectangularProductProgram.matrixProgram] current
        (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7) final ∧
      Persistent initial final ∧
      readVector (initial.indices 0) final.memory (current.indices outputSlot)=
        readMatrix current.memory (current.indices matrixSlot) (initial.indices 0) *ᵥ
          readVector (initial.indices 0) current.memory (current.indices vectorSlot) ∧
      (∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+2*initial.indices 0 ≤ a →
        final.memory a=current.memory a) ∧
      (∀ r,8 ≤ r → final.registers r=current.registers r) := by
  let prepared:=run (productSetup matrixSlot vectorSlot outputSlot) {current with pc:=0}
  have hz : current.indices 110910=0 := h.parameters.constants.1
  have hN : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  obtain ⟨hCount,hOne,hSource,hVec,hOutput⟩:=
    NLAIndividualAllocatedDirectionsABI.product_values {current with pc:=0} matrixSlot vectorSlot outputSlot hm hv ho hz
  have hSetup:=program_correct (productSetup matrixSlot vectorSlot outputSlot) {current with pc:=0} rfl
  have hPrepared : Persistent initial prepared :=
    (h.pc_transfer 0).run _ (setup_product_safe matrixSlot vectorSlot outputSlot)
  have hPrepMemory : prepared.memory=current.memory := run_memory _ {current with pc:=0}
  have hPrepReals : prepared.registers=current.registers := run_reals _ {current with pc:=0}
  obtain ⟨final,he,hh,hpc,h0,h1,h15,h16,hMeaning,hMemory,hIndices,hReals⟩:=
    columnProgram_correct (initial.indices 0) (current.indices matrixSlot) (current.indices vectorSlot)
      (current.indices outputSlot) {prepared with pc:=0} rfl (hCount.trans hN) hOne hSource hVec hOutput hMatrix hVector
  have hFinal : Persistent initial final :=
    (hPrepared.pc_transfer 0).large_output (current.indices outputSlot) (2*initial.indices 0) 47200 8
      (by decide) (by decide) hLower hUpper hIndices hMemory hReals
  refine ⟨final,?_,hFinal,?_,?_,?_⟩
  · have hc : ChainExecution [program (productSetup matrixSlot vectorSlot outputSlot),
        NLAOrdinaryRectangularProductProgram.matrixProgram] current
        (5+1+(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+1+0)) final :=
      .cons _ _ current prepared final 5 _ hSetup.1 hSetup.2.1
        (.cons _ [] prepared final final _ 0 he hh (.nil final))
    simpa only [show 5+1+(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+1+0)=
      NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7 by omega] using hc
  · simpa only [hPrepMemory] using hMeaning
  · intro a ha
    exact (hMemory a ha).trans (congrFun hPrepMemory a)

  · intro r hr
    exact (hReals r hr).trans (congrFun hPrepReals r)

end NLAIndividualAllocatedDirectionsExecution
end
