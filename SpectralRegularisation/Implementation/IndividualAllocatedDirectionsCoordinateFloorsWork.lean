module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMapWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateFramesWork

@[expose] public section

/-! Actual two in-place complex coordinate floors. Equality at the threshold
uses the unchanged branch, as in the approved field-computable formula. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def coordinateFloorSources : List Program := (NLAIndividualAllocatedDirectionsProgram.sources.drop 21).take 4

theorem coordinate_floors {initial current : MachineState} (h : Persistent initial current)
    (hSigma : current.registers 191=1) :
    ∃ final,ChainExecution coordinateFloorSources current (2*(17*initial.indices 0+10)) final ∧
      Persistent initial final ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 2)=
        (fun i=>coordinateFloor (current.registers 190)
          (readVector (initial.indices 0) current.memory (vectorBase initial 2) i)) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 3)=
        (fun i=>coordinateFloor (current.registers 190)
          (readVector (initial.indices 0) current.memory (vectorBase initial 3) i)) ∧
      (∀ a,a < vectorBase initial 2 → final.memory a=current.memory a) ∧
      (∀ r,6 ≤ r → final.registers r=current.registers r) := by
  have hAOut : current.indices 110012=vectorBase initial 2 := h.parameters.vector_base ⟨2,by decide⟩
  obtain ⟨hALower,hAUpper⟩:=vector_fresh_span initial ⟨2,by decide⟩
  obtain ⟨aState,hTA,hAState,hAValue,hFrameA,hRA⟩:=
    map_stage h 110012 (by decide) hSigma
      (by simpa only [hAOut] using hALower) (by simpa only [hAOut] using hAUpper)
  rw [hAOut] at hAValue
  have hAM : ∀ a,a < vectorBase initial 2 ∨ vectorBase initial 2+2*initial.indices 0 ≤ a →
      aState.memory a=current.memory a := by simpa only [hAOut] using hFrameA
  have hAB : vectorBase initial 2+2*initial.indices 0=vectorBase initial 3 := vector_base_next initial 2
  have hBAfter : readVector (initial.indices 0) aState.memory (vectorBase initial 3)=
      readVector (initial.indices 0) current.memory (vectorBase initial 3) :=
    vector_after _ _ _ _ _ hAB.le (fun a ha=>hAM a (Or.inr ha))
  have hBOut : aState.indices 110013=vectorBase initial 3 := hAState.parameters.vector_base ⟨3,by decide⟩
  have hSigmaA : aState.registers 191=1 := (hRA 191 (by decide)).trans hSigma
  obtain ⟨hBLower,hBUpper⟩:=vector_fresh_span initial ⟨3,by decide⟩
  obtain ⟨final,hTB,hFinal,hBValue,hFrameB,hRB⟩:=
    map_stage hAState 110013 (by decide) hSigmaA
      (by simpa only [hBOut] using hBLower) (by simpa only [hBOut] using hBUpper)
  rw [hBOut,hRA 190 (by decide),hBAfter] at hBValue
  have hBM : ∀ a,a < vectorBase initial 3 ∨ vectorBase initial 3+2*initial.indices 0 ≤ a →
      final.memory a=aState.memory a := by simpa only [hBOut] using hFrameB
  have hAFinal : readVector (initial.indices 0) final.memory (vectorBase initial 2)=
      (fun i=>coordinateFloor (current.registers 190)
        (readVector (initial.indices 0) current.memory (vectorBase initial 2) i)) :=
    (vector_prefix _ _ _ _ _ hAB.le (fun a ha=>hBM a (Or.inl ha))).trans hAValue
  have hAPrefix : ∀ a,a < vectorBase initial 2 → aState.memory a=current.memory a :=
    fun a ha=>hAM a (Or.inl ha)
  have hPrefix : ∀ a,a < vectorBase initial 2 → final.memory a=current.memory a :=
    prefix_forward _ _ _ _ _ _ (vector_base_mono initial (by decide)) hAPrefix hBM
  have hJoined:=NLARootSeedTriangularJoin.chain_append hTA _ final _ hTB
  refine ⟨final,?_,hFinal,hAFinal,hBValue,hPrefix,?_⟩
  · simpa only [coordinateFloorSources,NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc,
      show (17*initial.indices 0+10)+(17*initial.indices 0+10)=2*(17*initial.indices 0+10) by omega] using hJoined
  · intro r hr
    exact (hRB r hr).trans (hRA r hr)

end NLAIndividualAllocatedDirectionsExecution
end
