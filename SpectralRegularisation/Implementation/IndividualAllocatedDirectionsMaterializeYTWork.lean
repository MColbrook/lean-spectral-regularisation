module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsTransposeWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsGeometryWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! Actual ordinary Y-transpose, used for the final ordinary dual-row action. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem materialize_yt {initial current : MachineState} (h : Persistent initial current)
    (hn : 1 ≤ initial.indices 0)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,
      ChainExecution [program (transposeSetup 110002 110025),
        NLAOrdinaryRectangularTransposeProgram.transposeProgram] current ticks final ∧
      ticks ≤ initial.indices 0*(11*initial.indices 0+21)+22 ∧ Persistent initial final ∧
      readMatrix final.memory (initial.indices 31+arenaLength (initial.indices 0)) (initial.indices 0)=
        (readMatrix initial.memory (initial.indices 110002) (initial.indices 0)).transpose ∧
      (∀ a,a < initial.indices 31+arenaLength (initial.indices 0) ∨
        initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤ a →
        final.memory a=current.memory a) := by
  have hs : current.indices 110002=initial.indices 110002 := h.parameters.input 110002 (by simp)
  have ho : current.indices 110025=initial.indices 31+arenaLength (initial.indices 0) := h.parameters.matrix_pointers.2.2.2
  obtain ⟨hYLower,hYX,hXW,hWT⟩:=h.parameters.preparation_order
  have hYU:=h.parameters.vector_order.1
  have hEnd:=(h.parameters.vector_spans 110010 (by simp)).2
  have hLower : initial.indices 31 ≤ current.indices 110025 := by omega
  have hSep : current.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110025 := by
    rw [hs]
    exact hY.trans hLower
  have hUpper : current.indices 110025+2*(initial.indices 0*initial.indices 0) ≤ memoryEnd initial := by omega
  obtain ⟨ticks,final,hTrace,hTicks,hFinal,hMeaning,hMemory⟩:=
    transpose_stage h 110002 110025 (by decide) (by decide) hn hSep hLower hUpper
  refine ⟨ticks,final,hTrace,hTicks,hFinal,?_,?_⟩
  · rw [ho,h.input_matrix 110002 (by simp) hY] at hMeaning
    exact hMeaning
  · simpa only [ho] using hMemory

end NLAIndividualAllocatedDirectionsExecution
end
