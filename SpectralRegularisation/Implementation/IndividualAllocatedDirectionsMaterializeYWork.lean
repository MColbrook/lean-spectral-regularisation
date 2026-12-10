module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsCopyWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsGeometryWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! The fixed Y-copy call actually materializes the ordinary left label-major
matrix in the translated arena. No copied-array premise is a caller input. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem matrix_from_real_copy (n source output : ℕ) (before after : ℕ→ℝ)
    (hw : ∀ j,j < 2*(n*n) → after (output+j)=before (source+j)) :
    readMatrix after output n=readMatrix before source n := by
  ext i j
  have hi:=rowMajor_lt n i.val j.val i.isLt j.isLt
  apply Complex.ext
  · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,Nat.add_assoc] using hw (2*(n*i.val+j.val)) (by omega)
  · simpa only [readMatrix,NLAMatrixBlockGather.complexWord,Nat.add_assoc] using hw (2*(n*i.val+j.val)+1) (by omega)

theorem materialize_y {initial current : MachineState} (h : Persistent initial current)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,
      ChainExecution [program (copySetup 110002 110026 110006),copyWordsProgram] current ticks final ∧
      ticks ≤ 12*(initial.indices 0)^2+11 ∧ Persistent initial final ∧
      readMatrix final.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
        readMatrix initial.memory (initial.indices 110002) (initial.indices 0) ∧
      (∀ a,a < initial.indices 31+virtualLeft (initial.indices 0) ∨
        initial.indices 31+virtualLeft (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ≤ a →
        final.memory a=current.memory a) := by
  have hn : current.indices 110006=2*(initial.indices 0*initial.indices 0) := h.parameters.dimensions.2.2.2.1
  have hs : current.indices 110002=initial.indices 110002 := h.parameters.input 110002 (by simp)
  have ho : current.indices 110026=initial.indices 31+virtualLeft (initial.indices 0) := h.parameters.matrix_pointers.1
  obtain ⟨hLower,hYX,hXW,hWT⟩:=h.parameters.preparation_order
  have hYU:=h.parameters.vector_order.1
  have hEnd:=(h.parameters.vector_spans 110010 (by simp)).2
  have hSep : current.indices 110002+current.indices 110006 ≤ current.indices 110026 := by
    rw [hs,hn]
    exact hY.trans hLower
  have hUpper : current.indices 110026+current.indices 110006 ≤ memoryEnd initial := by rw [hn];omega
  obtain ⟨ticks,final,hTrace,hTicks,hFinal,hWords,hMemory⟩:=
    copy_stage h 110002 110026 110006 (by decide) (by decide) (Or.inr hSep) hLower hUpper
  refine ⟨ticks,final,hTrace,?_,hFinal,?_,?_⟩
  · calc
      ticks ≤ 6*(2*(initial.indices 0*initial.indices 0))+11 := by simpa only [hn] using hTicks
      _=12*(initial.indices 0)^2+11 := by ring
  · have hCopy : readMatrix final.memory (initial.indices 31+virtualLeft (initial.indices 0)) (initial.indices 0)=
        readMatrix current.memory (current.indices 110002) (initial.indices 0) := by
      apply matrix_from_real_copy
      intro j hj
      simpa only [ho] using hWords j (by rw [hn];exact hj)
    exact hCopy.trans (h.input_matrix 110002 (by simp) hY)
  · simpa only [ho,hn] using hMemory

end NLAIndividualAllocatedDirectionsExecution
end
