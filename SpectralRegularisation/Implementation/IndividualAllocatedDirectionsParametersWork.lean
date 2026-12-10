module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPointersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPersistentWork

@[expose] public section

/-! Views of the actual retained header equations at every caller stage. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLAIndividualAllocatedDirectionsProgram NLAIndividualPhysicalSigns

theorem Parameters.dimensions {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110000=initial.indices 0 ∧ current.indices 110900=initial.indices 31 ∧
      current.indices 110005=initial.indices 0*initial.indices 0 ∧
      current.indices 110006=2*(initial.indices 0*initial.indices 0) ∧ current.indices 110007=2*initial.indices 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩:=header_dimensions initial
  exact ⟨(h.indices 110000 (by simp [StableIndex])).trans h1,
    (h.indices 110900 (by simp [StableIndex])).trans h2,
    (h.indices 110005 (by simp [StableIndex])).trans h3,
    (h.indices 110006 (by simp [StableIndex])).trans h4,
    (h.indices 110007 (by simp [StableIndex])).trans h5⟩

theorem Parameters.constants {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110910=0 ∧ current.indices 110911=1 ∧
      current.indices 110912=2 ∧ current.indices 110913=10000 := by
  obtain ⟨h1,h2,h3,h4⟩:=header_constants initial
  exact ⟨(h.indices 110910 (by simp [StableIndex])).trans h1,
    (h.indices 110911 (by simp [StableIndex])).trans h2,
    (h.indices 110912 (by simp [StableIndex])).trans h3,
    (h.indices 110913 (by simp [StableIndex])).trans h4⟩

theorem Parameters.input {initial current : MachineState} (h : Parameters initial current)
    (i : ℕ) (hi : i∈[110001,110002,110003]) : current.indices i=initial.indices i := by
  have hs : StableIndex i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [StableIndex]
  exact (h.indices i hs).trans (header_index_frame initial i (Or.inr (Or.inr hi)))

theorem Parameters.virtual {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110020=virtualLeft (initial.indices 0) ∧
      current.indices 110021=virtualRight (initial.indices 0) ∧
      current.indices 110022=virtualWeights (initial.indices 0) ∧
      current.indices 110023=arenaLength (initial.indices 0) := by
  obtain ⟨h1,h2,h3,h4⟩:=header_virtual initial
  exact ⟨(h.indices 110020 (by simp [StableIndex])).trans h1,
    (h.indices 110021 (by simp [StableIndex])).trans h2,
    (h.indices 110022 (by simp [StableIndex])).trans h3,
    (h.indices 110023 (by simp [StableIndex])).trans h4⟩

theorem Parameters.matrix_pointers {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110026=initial.indices 31+virtualLeft (initial.indices 0) ∧
      current.indices 110027=initial.indices 31+virtualRight (initial.indices 0) ∧
      current.indices 110028=initial.indices 31+virtualWeights (initial.indices 0) ∧
      current.indices 110025=initial.indices 31+arenaLength (initial.indices 0) := by
  obtain ⟨h1,h2,h3,h4⟩:=header_matrix_pointers initial
  exact ⟨(h.indices 110026 (by simp [StableIndex])).trans h1,
    (h.indices 110027 (by simp [StableIndex])).trans h2,
    (h.indices 110028 (by simp [StableIndex])).trans h3,
    (h.indices 110025 (by simp [StableIndex])).trans h4⟩

theorem Parameters.vector_pointers {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110010=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0) ∧
      current.indices 110011=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
      current.indices 110012=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ∧
      current.indices 110013=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+6*initial.indices 0 ∧
      current.indices 110014=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+8*initial.indices 0 ∧
      current.indices 110015=initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+10*initial.indices 0 ∧
      current.indices 110016=memoryEnd initial := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=header_vector_pointers initial
  exact ⟨(h.indices 110010 (by simp [StableIndex])).trans h1,
    (h.indices 110011 (by simp [StableIndex])).trans h2,
    (h.indices 110012 (by simp [StableIndex])).trans h3,
    (h.indices 110013 (by simp [StableIndex])).trans h4,
    (h.indices 110014 (by simp [StableIndex])).trans h5,
    (h.indices 110015 (by simp [StableIndex])).trans h6,
    (h.indices 110016 (by simp [StableIndex])).trans h7⟩

theorem Parameters.real_output_pointers {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110030=initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0) ∧
      current.indices 110031=initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0 := by
  obtain ⟨h1,h2⟩:=header_real_output_pointers initial
  exact ⟨(h.indices 110030 (by simp [StableIndex])).trans h1,
    (h.indices 110031 (by simp [StableIndex])).trans h2⟩

end NLAIndividualAllocatedDirectionsState
end
