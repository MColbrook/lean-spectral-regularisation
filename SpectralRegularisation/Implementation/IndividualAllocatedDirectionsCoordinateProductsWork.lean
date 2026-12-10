module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsProductWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateFramesWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsSignPrefixWork

@[expose] public section

/-! Actual first two quadratic products form the ordinary reference
coordinates a=Y*u0 and b=v0*X from the packed nominal directions. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def coordinateProductSources : List Program := (NLAIndividualAllocatedDirectionsProgram.sources.drop 17).take 4

theorem coordinate_products {initial current : MachineState} (h : Persistent initial current)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hXT : readMatrix current.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose) :
    ∃ final,ChainExecution coordinateProductSources current
        (2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)) final ∧ Persistent initial final ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 2)=
        inputY initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 0) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 3)=
        readVector (initial.indices 0) current.memory (vectorBase initial 1) ᵥ* inputX initial ∧
      (∀ a,a < vectorBase initial 2 → final.memory a=current.memory a) ∧
      (∀ r,8 ≤ r → final.registers r=current.registers r) := by
  have hAOut : current.indices 110012=vectorBase initial 2 := h.parameters.vector_base ⟨2,by decide⟩
  have hU0 : current.indices 110010=vectorBase initial 0 := h.parameters.vector_base ⟨0,by decide⟩
  have hYBase : current.indices 110002=initial.indices 110002 := h.parameters.input 110002 (by simp)
  have hMA : current.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110012 := by
    rw [hYBase,hAOut]
    exact hY.trans (vector_base_ge initial 2)
  have hVA : current.indices 110010+2*initial.indices 0 ≤ current.indices 110012 := by
    rw [hU0,hAOut]
    exact vector_end_before initial (by decide)
  obtain ⟨hALower,hAUpper⟩:=vector_fresh_span initial ⟨2,by decide⟩
  obtain ⟨aState,hTA,hAState,hAValue,hFrameA,hRA⟩:=
    product_stage h 110002 110010 110012 (by decide) (by decide) (by decide) hMA hVA
      (by simpa only [hAOut] using hALower) (by simpa only [hAOut] using hAUpper)
  have hAM : ∀ a,a < vectorBase initial 2 ∨ vectorBase initial 2+2*initial.indices 0 ≤ a →
      aState.memory a=current.memory a := by simpa only [hAOut] using hFrameA
  have hAPrefix : ∀ a,a < vectorBase initial 2 → aState.memory a=current.memory a :=
    fun a ha=>hAM a (Or.inl ha)
  have hYRead : readMatrix current.memory (current.indices 110002) (initial.indices 0)=inputY initial :=
    h.input_matrix 110002 (by simp) hY
  rw [hAOut,hU0,hYRead] at hAValue
  have hBOut : aState.indices 110013=vectorBase initial 3 := hAState.parameters.vector_base ⟨3,by decide⟩
  have hV0 : aState.indices 110011=vectorBase initial 1 := hAState.parameters.vector_base ⟨1,by decide⟩
  have hXTPtr : aState.indices 110027=xtBase initial := hAState.parameters.xt_base
  have hMB : aState.indices 110027+2*(initial.indices 0*initial.indices 0) ≤ aState.indices 110013 := by
    rw [hXTPtr,hBOut]
    exact xt_before_vector initial 3
  have hVB : aState.indices 110011+2*initial.indices 0 ≤ aState.indices 110013 := by
    rw [hV0,hBOut]
    exact vector_end_before initial (by decide)
  obtain ⟨hBLower,hBUpper⟩:=vector_fresh_span initial ⟨3,by decide⟩
  obtain ⟨final,hTB,hFinal,hBValue,hFrameB,hRB⟩:=
    product_stage hAState 110027 110011 110013 (by decide) (by decide) (by decide) hMB hVB
      (by simpa only [hBOut] using hBLower) (by simpa only [hBOut] using hBUpper)
  have hBM : ∀ a,a < vectorBase initial 3 ∨ vectorBase initial 3+2*initial.indices 0 ≤ a →
      final.memory a=aState.memory a := by simpa only [hBOut] using hFrameB
  have hXTAfter : readMatrix aState.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (xt_before_vector initial 2) hAPrefix).trans hXT
  have hVAfter : readVector (initial.indices 0) aState.memory (vectorBase initial 1)=
      readVector (initial.indices 0) current.memory (vectorBase initial 1) :=
    vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hAPrefix
  rw [hBOut,hXTPtr,hV0,hXTAfter,hVAfter] at hBValue
  rw [transposed_column_row] at hBValue
  have hAFinal : readVector (initial.indices 0) final.memory (vectorBase initial 2)=
      inputY initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 0) :=
    (vector_prefix _ _ _ _ _ (vector_end_before initial (by decide))
      (fun a ha=>hBM a (Or.inl ha))).trans hAValue
  have hPrefix : ∀ a,a < vectorBase initial 2 → final.memory a=current.memory a :=
    prefix_forward _ _ _ _ _ _ (vector_base_mono initial (by decide)) hAPrefix hBM
  have hJoined:=NLARootSeedTriangularJoin.chain_append hTA _ final _ hTB
  refine ⟨final,?_,hFinal,hAFinal,hBValue,hPrefix,?_⟩
  · simpa only [coordinateProductSources,NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc,
      show (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+
        (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)=
        2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7) by omega] using hJoined
  · intro r hr
    exact (hRB r hr).trans (hRA r hr)

end NLAIndividualAllocatedDirectionsExecution
end
