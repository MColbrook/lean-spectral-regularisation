module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsTransposeWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsGeometryWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! Actual ordinary X-transpose materialization for the right sign forms. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem materialize_xt {initial current : MachineState} (h : Persistent initial current)
    (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,
      ChainExecution [program (transposeSetup 110001 110027),
        NLAOrdinaryRectangularTransposeProgram.transposeProgram] current ticks final ∧
      ticks ≤ initial.indices 0*(11*initial.indices 0+21)+22 ∧ Persistent initial final ∧
      readMatrix final.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
        (readMatrix initial.memory (initial.indices 110001) (initial.indices 0)).transpose ∧
      (∀ a,a < initial.indices 31+virtualRight (initial.indices 0) ∨
        initial.indices 31+virtualRight (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤ a →
        final.memory a=current.memory a) := by
  have hs : current.indices 110001=initial.indices 110001 := h.parameters.input 110001 (by simp)
  have ho : current.indices 110027=initial.indices 31+virtualRight (initial.indices 0) := h.parameters.matrix_pointers.2.1
  obtain ⟨hYLower,hYX,hXW,hWT⟩:=h.parameters.preparation_order
  have hYU:=h.parameters.vector_order.1
  have hEnd:=(h.parameters.vector_spans 110010 (by simp)).2
  have hLower : initial.indices 31 ≤ current.indices 110027 := by omega
  have hSep : current.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110027 := by
    rw [hs]
    exact hX.trans hLower
  have hUpper : current.indices 110027+2*(initial.indices 0*initial.indices 0) ≤ memoryEnd initial := by omega
  obtain ⟨ticks,final,hTrace,hTicks,hFinal,hMeaning,hMemory⟩:=
    transpose_stage h 110001 110027 (by decide) (by decide) hn hSep hLower hUpper
  refine ⟨ticks,final,hTrace,hTicks,hFinal,?_,?_⟩
  · rw [ho,h.input_matrix 110001 (by simp) hX] at hMeaning
    exact hMeaning
  · simpa only [ho] using hMemory

end NLAIndividualAllocatedDirectionsExecution
end
