module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork

@[expose] public section

/-! Half-open computed buffer spans. Small opaque lemmas keep all proofs
within the default resource limits; no limit is increased. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLAIndividualPhysicalSigns

theorem Parameters.preparation_order {initial current : MachineState} (h : Parameters initial current) :
    initial.indices 31 ≤ current.indices 110026 ∧
    current.indices 110026+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110027 ∧
    current.indices 110027+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110028 ∧
    current.indices 110028+initial.indices 0=current.indices 110025 := by
  obtain ⟨hy,hx,hw,hyt⟩:=h.matrix_pointers
  refine ⟨?_,?_,?_,?_⟩
  · simp only [hy] <;> omega
  · simp only [hy,hx,virtualRight,pow_two] <;> omega
  · simp only [hx,hw,virtualWeights,pow_two] <;> omega
  · simp only [hw,hyt,arenaLength] <;> omega

theorem Parameters.vector_order {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110025+2*(initial.indices 0*initial.indices 0)=current.indices 110010 ∧
    current.indices 110010+2*initial.indices 0=current.indices 110011 ∧
    current.indices 110011+2*initial.indices 0=current.indices 110012 ∧
    current.indices 110012+2*initial.indices 0=current.indices 110013 ∧
    current.indices 110013+2*initial.indices 0=current.indices 110014 ∧
    current.indices 110014+2*initial.indices 0=current.indices 110015 ∧
    current.indices 110015+2*initial.indices 0=memoryEnd initial := by
  have hyt : current.indices 110025=initial.indices 31+arenaLength (initial.indices 0) := h.matrix_pointers.2.2.2
  obtain ⟨hu0,hv0,ha,hb,hu,hv,hf⟩:=h.vector_pointers
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [hyt,hu0]
  · simp only [hu0,hv0]
  · simp only [hv0,ha] <;> omega
  · simp only [ha,hb] <;> omega
  · simp only [hb,hu] <;> omega
  · simp only [hu,hv] <;> omega
  · simp only [hv,memoryEnd] <;> omega

theorem Parameters.sign_order {initial current : MachineState} (h : Parameters initial current) :
    initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ current.indices 110026 ∧
    current.indices 110030+initial.indices 0=current.indices 110031 ∧
    current.indices 110031+initial.indices 0 ≤ current.indices 110026 := by
  have hy : current.indices 110026=initial.indices 31+virtualLeft (initial.indices 0) := h.matrix_pointers.1
  obtain ⟨hrU,hrV⟩:=h.real_output_pointers
  have hClear:=(arena_layout (initial.indices 0)).1
  refine ⟨?_,?_,?_⟩
  · simp only [hy] <;> omega
  · simp only [hrU,hrV]
  · simp only [hrV,hy] <;> omega

theorem Parameters.vector_spans {initial current : MachineState} (h : Parameters initial current) :
    ∀ slot,slot∈[110010,110011,110012,110013,110014,110015] →
      initial.indices 31 ≤ current.indices slot ∧ current.indices slot+2*initial.indices 0 ≤ memoryEnd initial := by
  obtain ⟨hu0,hv0,ha,hb,hu,hv,hf⟩:=h.vector_pointers
  intro slot hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [hu0,memoryEnd] <;> omega
  · simp only [hv0,memoryEnd] <;> omega
  · simp only [ha,memoryEnd] <;> omega
  · simp only [hb,memoryEnd] <;> omega
  · simp only [hu,memoryEnd] <;> omega
  · simp only [hv,memoryEnd] <;> omega

theorem Parameters.buffer_order {initial current : MachineState} (h : Parameters initial current) :
    initial.indices 31 ≤ current.indices 110026 ∧
    current.indices 110026+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110027 ∧
    current.indices 110027+2*(initial.indices 0*initial.indices 0) ≤ current.indices 110028 ∧
    current.indices 110028+initial.indices 0=current.indices 110025 ∧
    current.indices 110025+2*(initial.indices 0*initial.indices 0)=current.indices 110010 ∧
    current.indices 110010+2*initial.indices 0=current.indices 110011 ∧
    current.indices 110011+2*initial.indices 0=current.indices 110012 ∧
    current.indices 110012+2*initial.indices 0=current.indices 110013 ∧
    current.indices 110013+2*initial.indices 0=current.indices 110014 ∧
    current.indices 110014+2*initial.indices 0=current.indices 110015 ∧
    current.indices 110015+2*initial.indices 0=memoryEnd initial ∧
    initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ current.indices 110026 ∧
    current.indices 110030+initial.indices 0=current.indices 110031 ∧
    current.indices 110031+initial.indices 0 ≤ current.indices 110026 ∧
    (∀ slot,slot∈[110010,110011,110012,110013,110014,110015] →
      initial.indices 31 ≤ current.indices slot ∧ current.indices slot+2*initial.indices 0 ≤ memoryEnd initial) := by
  obtain ⟨h1,h2,h3,h4⟩:=h.preparation_order
  obtain ⟨h5,h6,h7,h8,h9,h10,h11⟩:=h.vector_order
  obtain ⟨h12,h13,h14⟩:=h.sign_order
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h.vector_spans⟩

end NLAIndividualAllocatedDirectionsState
end
