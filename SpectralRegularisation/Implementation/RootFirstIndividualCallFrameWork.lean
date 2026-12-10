module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallSetupWork

@[expose] public section

/-! Common physical frame for the skipped header and actual allocating
direction kernel. The full first-selection history stays at its source
snapshot. Only the exact current reference/selector/parameter meanings
are transported through new private scratch and fresh memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation

structure Frame (n : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  bits : final.indices 4500=initial.indices 4500
  memory_prefix : ∀ a : ℕ,a < initial.indices 31 → final.memory a=initial.memory a
  frontier_growth : initial.indices 31 ≤ final.indices 31
  frontier_bound : final.indices 31 ≤ initial.indices 31+10020*(n+1)^2
  metadata : ∀ i : ℕ,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  high_indices : ∀ i : ℕ,90000 ≤ i → (i<110000 ∨ 112000 ≤ i) →
    (i<121000 ∨ 121200 ≤ i) → final.indices i=initial.indices i
  reals : final.registers 89=initial.registers 89 ∧
    ∀ i : ℕ,113 ≤ i → i≠190 → i≠191 → final.registers i=initial.registers i

theorem Frame.reference {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState}
    (f : Frame n initial final)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    NLARootLiteralFirstSelection.Reference n A delta p final := by
  apply h.reference.transfer _ f.frontier_growth f.memory_prefix
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact f.dimension.trans h.reference.dimension.symm
  all_goals exact f.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))

theorem Frame.meanings {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState}
    (f : Frame n initial final)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    NLARootLiteralFirstSelection.SelectorMeaning initial final := by
  have hn : 2 ≤ initial.indices 0 := by rw [h.reference.dimension,←h.parameter_n];exact p.order
  have hs : NLAIndividualReferenceSelectorFrontData.SourcesBefore initial := by
    refine ⟨?_,?_,?_⟩
    · rw [h.selector_nodes,h.reference.dimension]
      exact h.reference.nodes_span
    · rw [h.selector_alpha,h.reference.dimension]
      exact h.statistics_spans.1
    · rw [h.selector_beta,h.reference.dimension]
      exact h.statistics_spans.2.1
  apply NLARootLiteralFirstSelection.selector_meaning_transfer hn hs _
    (f.reals.2 114000 (by decide) (by decide) (by decide))
    (f.reals.2 114001 (by decide) (by decide) (by decide)) f.memory_prefix
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact f.dimension.trans h.reference.dimension.symm
  all_goals exact f.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))

theorem Frame.parameter_words {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState}
    (f : Frame n initial final)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    NLARootLiteralFirstSelection.ParameterWords n delta final p := by
  have hi : NLARootLiteralFirstSelection.ParameterWords n delta initial p :=
    ⟨h.parameter_n,h.parameter_depth,h.parameter_delta,h.parameter_L,h.parameter_radius⟩
  exact hi.transfer (f.high_indices 91010 (by decide) (Or.inl (by decide)) (Or.inl (by decide)))
    (f.reals.2 106180 (by decide) (by decide) (by decide))

theorem frame_of_kernel {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial kernel : MachineState} {k : ℕ}
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial)
    (hk : NLAIndividualAllocatedDirections.Result (directionInput initial) kernel k) :
    Frame n initial kernel := by
  have hi:=direction_inputs_from_selection n A delta seedProgram p initial h
  have I (i : ℕ) (hLo : 90000 ≤ i) (hK : i<110000 ∨ 112000 ≤ i)
      (hOur : i<121000 ∨ 121200 ≤ i) : kernel.indices i=initial.indices i := by
    apply (hk.persistent.high i hLo hK).trans
    apply direction_input_index_frame initial i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  refine ⟨hk.dimension.trans hi.dimension,?_,?_,?_,?_,?_,I,?_,?_⟩
  · exact hk.bits.trans (direction_input_index_frame initial 4500 (by decide))
  · intro a ha
    have ha' : a<(directionInput initial).indices 31 := by rw [hi.frontier];exact ha
    exact (hk.persistent.memory a (Or.inl ha')).trans (congrFun hi.memory a)
  · rw [hk.frontier,NLAIndividualAllocatedDirectionsState.memoryEnd,hi.frontier]
    omega
  · simpa only [hi.frontier,hi.dimension] using hk.frontier_bound
  · intro i hLo hHi h31
    apply (hk.metadata i hLo hHi h31).trans
    apply direction_input_index_frame initial i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · exact (hk.persistent.reals 89 (Or.inl rfl)).trans (congrFun hi.reals 89)
  · intro i hLo h190 h191
    exact (hk.persistent.reals i (Or.inr ⟨hLo,h190,h191⟩)).trans (congrFun hi.reals i)

theorem header_index_frame (s : MachineState) (i : ℕ) (hi : i<121000 ∨ 121200 ≤ i) :
    (headerData s).indices i=s.indices i := by
  have h0 : i≠121090 := by omega
  have h1 : i≠121091 := by omega
  have h2 : i≠121092 := by omega
  simp only [headerData,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]

theorem frame_of_header {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial : MachineState}
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) (pc : ℕ) :
    Frame n initial {headerData initial with pc:=pc} := by
  refine ⟨(header_index_frame initial 0 (Or.inl (by decide))).trans h.reference.dimension,
    header_index_frame initial 4500 (Or.inl (by decide)),fun _ _=>rfl,?_,?_,?_,?_,rfl,fun _ _ _ _=>rfl⟩
  · rw [header_index_frame initial 31 (Or.inl (by decide))]
  · rw [header_index_frame initial 31 (Or.inl (by decide))]
    omega
  · intro i hLo hHi h31
    exact header_index_frame initial i (Or.inl (by omega))
  · intro i hLo hKernel hOwn
    exact header_index_frame initial i hOwn

end NLARootFirstIndividualCall
end

