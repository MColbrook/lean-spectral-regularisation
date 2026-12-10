module

public import SpectralRegularisation.Implementation.RootSeedPrefixStateTransferWork
public import SpectralRegularisation.Implementation.RootSeedPrefixEigenvectorsWork
public import SpectralRegularisation.Implementation.RootSeedPrefixDimensionsWork

@[expose] public section

/-! Execute the one actual F producer from the computed target. Candidate
coefficient-matrix invertibility, source spans and actual eigenvector
equations are all discharged from the earlier executed stage result. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixF
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLARootSeedPrefixTargetData NLARootSeedPhysicalGramVector NLAMatrixMemoryRefinement

structure Result (q R : ℕ) (initial coefficient final : MachineState) : Prop
    extends NLARootSeedPrefixCoefficientTarget.Result q R initial coefficient final where
  f_span : final.indices 91060+2*(initial.indices 0*initial.indices 0) ≤ final.indices 91070
  live_frontier : final.indices 31=final.indices 91070
  independent : LinearIndependent ℂ (matrixColumn (initial.indices 0) (final.indices 91060) final.memory)
  eigenvectors : ∀ j : Fin (initial.indices 0),
    Matrix.toEuclideanCLM (n:=Fin (initial.indices 0)) (𝕜:=ℂ)
      (readMatrix final.memory (final.indices 34) (initial.indices 0))
      (matrixColumn (initial.indices 0) (final.indices 91060) final.memory j)=
    readComplex final.memory (final.indices 91051) j •
      matrixColumn (initial.indices 0) (final.indices 91060) final.memory j

theorem f_correct (q R : ℕ) (initial coefficient input : MachineState)
    (h : NLARootSeedPrefixCoefficientTarget.Result q R initial coefficient input) :
    ∃ ticks final,execute NLASeedEigenvectorDirectProgram.eigenvectorProgram ticks {input with pc:=0}=some final ∧
      Halted NLASeedEigenvectorDirectProgram.eigenvectorProgram final ∧
      ticks ≤ 200*(initial.indices 0+1)^3 ∧ Result q R initial coefficient final := by
  have hCount : input.indices 0=initial.indices 0 := h.target.dimension.trans h.coefficient_output.count
  have hNodes : input.indices 91051+2*input.indices 0 ≤ input.indices 31 := by
    rw [h.target.dimension]
    exact h.target.nodes_end
  obtain ⟨ticks,final,he,hh,_,hClock,hF⟩ := NLASeedEigenvectorDirect.eigenvectorProgram_correct
    {input with pc:=0} rfl hNodes h.target.coefficient_data.product_end
  have hFraw : NLASeedEigenvectorDirect.Result input final :=
    ⟨hF.dimension,hF.bits,hF.metadata,hF.frontier,hF.output_pointer,hF.live_frontier,hF.vandermonde,
      hF.product,hF.memory_frame,hF.high_indices,hF.real_frame⟩
  have hFrame : Frame input final := frame_f hFraw
  have hFinal := h.transfer hFrame
  have hFinalCount : final.indices 0=initial.indices 0 := hF.dimension.trans hCount
  have hSpan := NLASeedEigenvectorGramBridge.result_source_span hFraw
  have hIndependent := NLARootSeedPrefixEigenvectors.f_linearIndependent h.target hFraw
  have hNode (j : Fin (input.indices 0)) : readComplex final.memory (final.indices 91051) j=
      readComplex input.memory (input.indices 91051) j := by
    rw [hFrame.indices 91051 (by unfold StableIndex;omega)]
    exact word_prefix _ _ _ input.memory final.memory hNodes hF.prefix j.val j.is_lt
  have hEig : ∀ j : Fin (input.indices 0),
      Matrix.toEuclideanCLM (n:=Fin (input.indices 0)) (𝕜:=ℂ)
        (readMatrix final.memory (final.indices 34) (input.indices 0))
        (matrixColumn (input.indices 0) (final.indices 91060) final.memory j)=
      readComplex final.memory (final.indices 91051) j •
        matrixColumn (input.indices 0) (final.indices 91060) final.memory j := by
    intro j
    rw [hNode j]
    exact NLARootSeedPrefixEigenvectors.f_eigenvectors h.target hFraw j
  refine ⟨ticks,final,he,hh,?_,⟨hFinal,?_,?_,?_,?_⟩⟩
  · simpa only [hCount] using hClock
  · simpa only [hFinalCount] using hSpan.le
  · exact hF.frontier.trans hF.live_frontier.symm
  · exact NLARootSeedPrefixDimensions.independent_resize _ _ _ hFinalCount _ hIndependent
  · exact NLARootSeedPrefixDimensions.eigenvectors_resize _ _ _ _ _ hCount _ hEig

end NLARootSeedPrefixF
end
