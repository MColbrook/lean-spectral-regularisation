module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateProductsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCoordinateFloorsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsReconstructionWork

@[expose] public section

/-! The twelve actual coordinate kernels, joined without prepared-array
premises. The floor and all four products retain their charged clocks. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

def coordinateTailSources : List Program := (NLAIndividualAllocatedDirectionsProgram.sources.drop 17).take 12

theorem coordinate_tail {initial current : MachineState} (h : Persistent initial current)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hXT : readMatrix current.memory (xtBase initial) (initial.indices 0)=(inputX initial).transpose)
    (hYT : readMatrix current.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose)
    (hTheta : current.registers 190=threshold (inputX initial) (inputY initial))
    (hSigma : current.registers 191=1) :
    ∃ final,ChainExecution coordinateTailSources current
        (4*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+
          2*(17*initial.indices 0+10)) final ∧ Persistent initial final ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 4)=
        adjustedColumn (inputX initial) (inputY initial)
          (readVector (initial.indices 0) current.memory (vectorBase initial 0)) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 5)=
        adjustedRow (inputX initial) (inputY initial)
          (readVector (initial.indices 0) current.memory (vectorBase initial 1)) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 2)=
        (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
          ((inputY initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 0)) i)) ∧
      readVector (initial.indices 0) final.memory (vectorBase initial 3)=
        (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
          ((readVector (initial.indices 0) current.memory (vectorBase initial 1) ᵥ* inputX initial) i)) ∧
      (∀ a,a < vectorBase initial 2 → final.memory a=current.memory a) ∧
      (∀ r,8 ≤ r → final.registers r=current.registers r) := by
  obtain ⟨products,hTP,hProducts,hA,hB,hPP,hPR⟩:=coordinate_products h hY hXT
  have hSigmaP : products.registers 191=1 := (hPR 191 (by decide)).trans hSigma
  obtain ⟨floored,hTF,hFloored,hAF,hBF,hFP,hFR⟩:=coordinate_floors hProducts hSigmaP
  have hAFormula : readVector (initial.indices 0) floored.memory (vectorBase initial 2)=
      (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
        ((inputY initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 0)) i)) := by
    simpa only [hPR 190 (by decide),hTheta,hA] using hAF
  have hBFormula : readVector (initial.indices 0) floored.memory (vectorBase initial 3)=
      (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
        ((readVector (initial.indices 0) current.memory (vectorBase initial 1) ᵥ* inputX initial) i)) := by
    simpa only [hPR 190 (by decide),hTheta,hB] using hBF
  have hYTProducts : readMatrix products.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (yt_before_vector initial 2) hPP).trans hYT
  have hYTFloored : readMatrix floored.memory (ytBase initial) (initial.indices 0)=(inputY initial).transpose :=
    (NLAIndividualAllocatedDirectionsState.matrix_prefix _ _ _ _ _ (yt_before_vector initial 2) hFP).trans hYTProducts
  obtain ⟨final,hTR,hFinal,hU,hV,hRP,hRR⟩:=reconstruct_directions hFloored hX hYTFloored
  have hAFinal : readVector (initial.indices 0) final.memory (vectorBase initial 2)=
      (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
        ((inputY initial *ᵥ readVector (initial.indices 0) current.memory (vectorBase initial 0)) i)) :=
    (vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hRP).trans hAFormula
  have hBFinal : readVector (initial.indices 0) final.memory (vectorBase initial 3)=
      (fun i=>coordinateFloor (threshold (inputX initial) (inputY initial))
        ((readVector (initial.indices 0) current.memory (vectorBase initial 1) ᵥ* inputX initial) i)) :=
    (vector_prefix _ _ _ _ _ (vector_end_before initial (by decide)) hRP).trans hBFormula
  have hUFinal : readVector (initial.indices 0) final.memory (vectorBase initial 4)=
      adjustedColumn (inputX initial) (inputY initial)
        (readVector (initial.indices 0) current.memory (vectorBase initial 0)) := by
    simpa only [hAFormula,adjustedColumn] using hU
  have hVFinal : readVector (initial.indices 0) final.memory (vectorBase initial 5)=
      adjustedRow (inputX initial) (inputY initial)
        (readVector (initial.indices 0) current.memory (vectorBase initial 1)) := by
    simpa only [hBFormula,adjustedRow] using hV
  have hPrefix : ∀ a,a < vectorBase initial 2 → final.memory a=current.memory a := by
    intro a ha
    exact (hRP a (lt_of_lt_of_le ha (vector_base_mono initial (by decide)))).trans
      ((hFP a ha).trans (hPP a ha))
  have hJoinedPF:=NLARootSeedTriangularJoin.chain_append hTP _ floored _ hTF
  have hJoined:=NLARootSeedTriangularJoin.chain_append hJoinedPF _ final _ hTR
  refine ⟨final,?_,hFinal,hUFinal,hVFinal,hAFinal,hBFinal,hPrefix,?_⟩
  · simpa only [coordinateTailSources,coordinateProductSources,coordinateFloorSources,reconstructionSources,
      NLAIndividualAllocatedDirectionsProgram.sources,List.drop,List.take,
      List.cons_append,List.nil_append,List.append_assoc,
      show 2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+
        2*(17*initial.indices 0+10)+2*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)=
        4*(NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+7)+2*(17*initial.indices 0+10) by omega] using hJoined
  · intro r hr
    exact (hRR r hr).trans ((hFR r (by omega)).trans (hPR r hr))

end NLAIndividualAllocatedDirectionsExecution
end
