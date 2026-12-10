module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallSetupWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallBranchWork

@[expose] public section

/-! The physical direction certificate at the unchanged current reference.
All vectors and coordinates are actual kernel outputs. The ordinary dual
row, theta boundary, exact dyadic scale and weighted projector mass are
inherited unchanged from the checked direction130 producer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation

theorem called_certificate (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial final : MachineState) (ticks : ℕ)
    (h : Result n A delta seedProgram p initial final ticks) (hCall : initial.indices 120190=1) :
    1048576 ≤ n ∧ NLARootLocalStagePotential.paperM n 0<NLAIndividualReferenceSelector.badCount final ∧
      n ≤ NLAIndividualReferenceSelector.totalWeight final ∧
      ∃ k : ℕ,
        NLAIndividualAllocatedDirectionsMath.Certificate n
          (NLARootLiteralFirstSelection.matrix n final 120002)
          (NLARootLiteralFirstSelection.matrix n final 120003)
          (fun i : Fin n=>(NLAIndividualReferenceSelector.weight final i.val:ℝ))
          (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110010))
          (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110011))
          (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110014))
          (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110015)) k ∧
        (∀ slot : ℕ,slot∈[110010,110011,110012,110013,110014,110015] →
          initial.indices 31 ≤ final.indices slot ∧ final.indices slot+2*n ≤ final.indices 31) ∧
        NLAIndividualMatrixVector.readVector n final.memory (final.indices 110012)=
          (NLARootLiteralFirstSelection.matrix n final 120003).mulVec
            (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110014)) ∧
        NLAIndividualMatrixVector.readVector n final.memory (final.indices 110013)=
          Matrix.vecMul (NLAIndividualMatrixVector.readVector n final.memory (final.indices 110015))
            (NLARootLiteralFirstSelection.matrix n final 120002) ∧
        final.registers 190=NLAIndividualCoordinateAdjustment.threshold
          (NLARootLiteralFirstSelection.matrix n final 120002)
          (NLARootLiteralFirstSelection.matrix n final 120003) ∧ 0<final.registers 190 := by
  have hi:=direction_inputs_from_selection n A delta seedProgram p initial h.first_selection
  have hN:=hi.dimension
  subst n
  obtain ⟨tk,k,kernel,_,_,_,hk,hm,hIdx,hRegs,_⟩:=h.called hCall
  have hX : NLAIndividualAllocatedDirectionsExecution.inputX (directionInput initial)=
      NLARootLiteralFirstSelection.matrix ((directionInput initial).indices 0) final 120002 := by
    unfold NLAIndividualAllocatedDirectionsExecution.inputX
    rw [hi.memory,hi.x_pointer]
    exact (NLARootLiteralFirstSelection.matrix_prefix _ 120002 initial final
      (h.high_indices 120002 (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
      h.first_selection.reference.x_span h.memory_prefix).symm
  have hW : NLAIndividualAllocatedDirectionsExecution.inputY (directionInput initial)=
      NLARootLiteralFirstSelection.matrix ((directionInput initial).indices 0) final 120003 := by
    unfold NLAIndividualAllocatedDirectionsExecution.inputY
    rw [hi.memory,hi.w_pointer]
    exact (NLARootLiteralFirstSelection.matrix_prefix _ 120003 initial final
      (h.high_indices 120003 (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
      h.first_selection.reference.w_span h.memory_prefix).symm
  have hWeights : NLAIndividualAllocatedDirectionsExecution.inputWeights (directionInput initial)=
      (fun i : Fin ((directionInput initial).indices 0)=>(NLAIndividualReferenceSelector.weight final i.val:ℝ)) := by
    funext i
    exact (hi.weights i).trans (congrArg (fun q : ℕ=>(q:ℝ))
      (h.meanings.weight i.val (by rw [h.first_selection.reference.dimension];exact i.isLt)).symm)
  have hCert:=hk.physical_certificate
  rw [hX,hW,hWeights,←hm,←hIdx] at hCert
  have hCoords:=hk.physical_coordinates
  rw [hX,hW,←hm,←hIdx] at hCoords
  have hTheta:=hk.theta
  rw [hX,hW,←hRegs] at hTheta
  have hBranch:=selection_individual_branch _ A delta seedProgram p initial h.first_selection hCall
  refine ⟨hBranch.1,?_,?_,k,hCert,?_,hCoords.1,hCoords.2,hTheta,?_⟩
  · rw [h.meanings.bad]
    exact hBranch.2.1
  · rw [h.meanings.total]
    exact hBranch.2.2
  · intro slot hSlot
    have hs:=hk.output_spans slot hSlot
    rw [hi.frontier,←hIdx] at hs
    exact hs
  · rw [hTheta]
    apply NLAIndividualCoordinateAdjustment.threshold_positive
    rw [←h.first_selection.parameter_n]
    have:=p.order
    omega

end NLARootFirstIndividualCall
end

