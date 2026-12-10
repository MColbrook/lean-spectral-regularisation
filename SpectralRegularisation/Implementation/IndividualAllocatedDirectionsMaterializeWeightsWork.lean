module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCopyWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsGeometryWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! Actual real-weight materialization for the sign kernel's arbitrary
nonnegative weights; no pre-encoded moments or weight table is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem materialize_weights {initial current : MachineState} (h : Persistent initial current)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,
      ChainExecution [program (copySetup 110003 110028 110000),copyWordsProgram] current ticks final ∧
      ticks ≤ 6*initial.indices 0+11 ∧ Persistent initial final ∧
      (∀ i : Fin (initial.indices 0),
        final.memory (initial.indices 31+virtualWeights (initial.indices 0)+i.val)=
          initial.memory (initial.indices 110003+i.val)) ∧
      (∀ a,a < initial.indices 31+virtualWeights (initial.indices 0) ∨
        initial.indices 31+virtualWeights (initial.indices 0)+initial.indices 0 ≤ a →
        final.memory a=current.memory a) := by
  have hn : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  have hs : current.indices 110003=initial.indices 110003 := h.parameters.input 110003 (by simp)
  have ho : current.indices 110028=initial.indices 31+virtualWeights (initial.indices 0) := h.parameters.matrix_pointers.2.2.1
  obtain ⟨hYLower,hYX,hXW,hWT⟩:=h.parameters.preparation_order
  have hYU:=h.parameters.vector_order.1
  have hEnd:=(h.parameters.vector_spans 110010 (by simp)).2
  have hLower : initial.indices 31 ≤ current.indices 110028 := by omega
  have hSep : current.indices 110003+current.indices 110000 ≤ current.indices 110028 := by
    rw [hs,hn]
    exact hW.trans hLower
  have hUpper : current.indices 110028+current.indices 110000 ≤ memoryEnd initial := by rw [hn];omega
  obtain ⟨ticks,final,hTrace,hTicks,hFinal,hWords,hMemory⟩:=
    copy_stage h 110003 110028 110000 (by decide) (by decide) (Or.inr hSep) hLower hUpper
  refine ⟨ticks,final,hTrace,by simpa only [hn] using hTicks,hFinal,?_,?_⟩
  · intro i
    have hw:=hWords i.val (by rw [hn];exact i.isLt)
    rw [ho] at hw
    exact hw.trans (h.input_weight hW i)
  · simpa only [ho,hn] using hMemory

end NLAIndividualAllocatedDirectionsExecution
end
