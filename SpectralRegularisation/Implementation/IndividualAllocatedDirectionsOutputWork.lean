module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsRootWork

@[expose] public section

/-! Physical output views of the internally constructed complete caller
certificate. These lemmas add no input assumptions or execution oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirections
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualAllocatedDirectionsExecution

theorem Result.physical_certificate {initial final : MachineState} {k : ℕ} (h : Result initial final k) :
    NLAIndividualAllocatedDirectionsMath.Certificate (initial.indices 0)
      (inputX initial) (inputY initial) (inputWeights initial)
      (readVector (initial.indices 0) final.memory (final.indices 110010))
      (readVector (initial.indices 0) final.memory (final.indices 110011))
      (readVector (initial.indices 0) final.memory (final.indices 110014))
      (readVector (initial.indices 0) final.memory (final.indices 110015)) k := by
  have h0 : final.indices 110010=vectorBase initial 0 := h.persistent.parameters.vector_base ⟨0,by decide⟩
  have h1 : final.indices 110011=vectorBase initial 1 := h.persistent.parameters.vector_base ⟨1,by decide⟩
  have h4 : final.indices 110014=vectorBase initial 4 := h.persistent.parameters.vector_base ⟨4,by decide⟩
  have h5 : final.indices 110015=vectorBase initial 5 := h.persistent.parameters.vector_base ⟨5,by decide⟩
  simpa only [h0,h1,h4,h5] using h.certificate

theorem Result.physical_coordinates {initial final : MachineState} {k : ℕ} (h : Result initial final k) :
    readVector (initial.indices 0) final.memory (final.indices 110012)=
      inputY initial *ᵥ readVector (initial.indices 0) final.memory (final.indices 110014) ∧
    readVector (initial.indices 0) final.memory (final.indices 110013)=
      readVector (initial.indices 0) final.memory (final.indices 110015) ᵥ* inputX initial := by
  have h2 : final.indices 110012=vectorBase initial 2 := h.persistent.parameters.vector_base ⟨2,by decide⟩
  have h3 : final.indices 110013=vectorBase initial 3 := h.persistent.parameters.vector_base ⟨3,by decide⟩
  have h4 : final.indices 110014=vectorBase initial 4 := h.persistent.parameters.vector_base ⟨4,by decide⟩
  have h5 : final.indices 110015=vectorBase initial 5 := h.persistent.parameters.vector_base ⟨5,by decide⟩
  simpa only [h2,h3,h4,h5] using And.intro h.left_coordinates h.right_coordinates

theorem Result.output_spans {initial final : MachineState} {k : ℕ} (h : Result initial final k)
    (slot : ℕ) (hSlot : slot∈[110010,110011,110012,110013,110014,110015]) :
    initial.indices 31 ≤ final.indices slot ∧ final.indices slot+2*initial.indices 0 ≤ final.indices 31 := by
  have hRange : 110010 ≤ slot ∧ slot < 110016 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hSlot
    omega
  let offset : Fin 6:=⟨slot-110010,by omega⟩
  have hEq : 110010+offset.val=slot := by dsimp only [offset];omega
  have hPointer:=h.persistent.parameters.vector_base offset
  rw [hEq] at hPointer
  rw [hPointer,h.frontier]
  exact vector_fresh_span initial offset

theorem Result.frontier_bound {initial final : MachineState} {k : ℕ} (h : Result initial final k) :
    final.indices 31 ≤ initial.indices 31+10020*(initial.indices 0+1)^2 := by
  rw [h.frontier,memoryEnd]
  have hb:=allocation_bound (initial.indices 0)
  omega

end NLAIndividualAllocatedDirections
end
