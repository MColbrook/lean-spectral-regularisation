module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsProductWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateFramesWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsSignPrefixWork

@[expose] public section

/-! Actual final quadratic actions u=X*a and vrow=b*Y. The Y transpose is
the previously materialized ordinary transpose, without conjugation. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def reconstructionSources : List Program := (NLAIndividualAllocatedDirectionsProgram.sources.drop 25).take 4

theorem reconstruct_directions {initial current : MachineState} (h : Persistent initial current)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hYT : readMatrix current.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose) :
    ∃ final,ChainExecution reconstructionSources current
        (2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)) final ∧ Persistent initial final ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 4)=
        inputX initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 2) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 5)=
        readVector (initial.indices 0) current.memory (vectorBase initial 3) ᵥ* inputY initial ∧
      (∀ a,a < vectorBase initial 4 → final.memory a=current.memory a) ∧
      (∀ r,8 ≤ r → final.registers r=current.registers r) := by
  have hUOut : current.indices 110014=vectorBase initial 4 := h.parameters.vector_base ⟨4,by decide⟩
  have hA : current.indices 110012=vectorBase initial 2 := h.parameters.vector_base ⟨2,by decide⟩
  have hXBase : current.indices 110001=initial.indices 110001 := h.parameters.input 110001 (by simp)
  have hMU : current.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110014 := by
    rw [hXBase,hUOut]
    exact hX.trans (vector_base_ge initial 4)
  have hVU : current.indices 110012+2*initial.indices 0 ≤ current.indices 110014 := by
    rw [hA,hUOut]
    exact vector_end_before initial (by decide)
  obtain ⟨hULower,hUUpper⟩:=vector_fresh_span initial ⟨4,by decide⟩
  obtain ⟨uState,hTU,hUState,hUValue,hFrameU,hRU⟩:=
    product_stage h 110001 110012 110014 (by decide) (by decide) (by decide) hMU hVU
      (by simpa only [hUOut] using hULower) (by simpa only [hUOut] using hUUpper)
  have hUM : ∀ a,a < vectorBase initial 4 ∨ vectorBase initial 4+2*initial.indices 0 ≤ a →
      uState.memory a=current.memory a := by simpa only [hUOut] using hFrameU
  have hUPrefix : ∀ a,a < vectorBase initial 4 → uState.memory a=current.memory a :=
    fun a ha=>hUM a (Or.inl ha)
  have hXRead : readMatrix current.memory (current.indices 110001) (initial.indices 0)=inputX initial :=
    h.input_matrix 110001 (by simp) hX
  rw [hUOut,hA,hXRead] at hUValue
  have hVOut : uState.indices 110015=vectorBase initial 5 := hUState.parameters.vector_base ⟨5,by decide⟩
  have hB : uState.indices 110013=vectorBase initial 3 := hUState.parameters.vector_base ⟨3,by decide⟩
  have hYTPtr : uState.indices 110025=ytBase initial := hUState.parameters.yt_base
  have hMV : uState.indices 110025+2*(initial.indices 0*initial.indices 0) ≤ uState.indices 110015 := by
    rw [hYTPtr,hVOut]
    exact yt_before_vector initial 5
  have hVV : uState.indices 110013+2*initial.indices 0 ≤ uState.indices 110015 := by
    rw [hB,hVOut]
    exact vector_end_before initial (by decide)
  obtain ⟨hVLower,hVUpper⟩:=vector_fresh_span initial ⟨5,by decide⟩
  obtain ⟨final,hTV,hFinal,hVValue,hFrameV,hRV⟩:=
    product_stage hUState 110025 110013 110015 (by decide) (by decide) (by decide) hMV hVV
      (by simpa only [hVOut] using hVLower) (by simpa only [hVOut] using hVUpper)
  have hVM : ∀ a,a < vectorBase initial 5 ∨ vectorBase initial 5+2*initial.indices 0 ≤ a →
      final.memory a=uState.memory a := by simpa only [hVOut] using hFrameV
  have hYTAfter : readMatrix uState.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (yt_before_vector initial 4) hUPrefix).trans hYT
  have hBAfter : readVector (initial.indices 0) uState.memory (vectorBase initial 3)=
      readVector (initial.indices 0) current.memory (vectorBase initial 3) :=
    vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hUPrefix
  rw [hVOut,hYTPtr,hB,hYTAfter,hBAfter] at hVValue
  rw [transposed_column_row] at hVValue
  have hUFinal : readVector (initial.indices 0) final.memory (vectorBase initial 4)=
      inputX initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 2) :=
    (vector_prefix _ _ _ _ _ (vector_end_before initial (by decide))
      (fun a ha=>hVM a (Or.inl ha))).trans hUValue
  have hPrefix : ∀ a,a < vectorBase initial 4 → final.memory a=current.memory a :=
    prefix_forward _ _ _ _ _ _ (vector_base_mono initial (by decide)) hUPrefix hVM
  have hJoined:=NLARootSeedTriangularJoin.chain_append hTU _ final _ hTV
  refine ⟨final,?_,hFinal,hUFinal,hVValue,hPrefix,?_⟩
  · simpa only [reconstructionSources,NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc,
      show (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+
        (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)=
        2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7) by omega] using hJoined
  · intro r hr
    exact (hRV r hr).trans (hRU r hr)

end NLAIndividualAllocatedDirectionsExecution
end
