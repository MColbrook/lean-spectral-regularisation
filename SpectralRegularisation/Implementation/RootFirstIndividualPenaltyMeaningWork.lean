module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyOutputWork

@[expose] public section

/-! Reattach exact current source/selector/parameter meanings through the
actual fresh E-table writes and read-only coefficient execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation

theorem input_selector_sources {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial ticks) :
    NLAIndividualReferenceSelectorFrontData.SourcesBefore initial := by
  have I (i : ℕ) (hi : i∈[114001,114002,114003]) : initial.indices i=selected.indices i := by
    apply h.high_indices i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (Or.inr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
  refine ⟨?_,?_,?_⟩
  · rw [I 114001 (by decide),h.dimension,h.first_selection.selector_nodes]
    exact h.first_selection.reference.nodes_span.trans h.frontier_growth
  · rw [I 114002 (by decide),h.dimension,h.first_selection.selector_alpha]
    exact h.first_selection.statistics_spans.1.trans h.frontier_growth
  · rw [I 114003 (by decide),h.dimension,h.first_selection.selector_beta]
    exact h.first_selection.statistics_spans.2.1.trans h.frontier_growth

theorem output_reference {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected initial ready final : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial ticks)
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    NLARootLiteralFirstSelection.Reference n A delta p final := by
  have hV:=output_values hc hp
  apply h.reference.transfer _ _ (fun a ha=>output_memory hc hp a (Or.inl ha))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact hV.1.trans h.dimension.symm
    all_goals exact output_high_indices hc hp _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  · rw [hV.2.2.2.2.1]
    omega

theorem output_meanings {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected initial ready final : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial ticks)
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    NLARootLiteralFirstSelection.SelectorMeaning initial final := by
  have hn : 2 ≤ initial.indices 0 := by
    rw [h.dimension,←h.first_selection.parameter_n]
    exact p.order
  apply NLARootLiteralFirstSelection.selector_meaning_transfer hn (input_selector_sources h) _
    (output_reals hc hp 114000 (by decide) (by decide) (by decide) (Or.inl (by decide)))
    (output_reals hc hp 114001 (by decide) (by decide) (by decide) (Or.inl (by decide)))
    (fun a ha=>output_memory hc hp a (Or.inl ha))
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (output_values hc hp).1.trans h.dimension.symm
  all_goals exact output_high_indices hc hp _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))

theorem output_parameter_words {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected initial ready final : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial ticks)
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    NLARootLiteralFirstSelection.ParameterWords n delta final p :=
  h.parameter_words.transfer
    (output_high_indices hc hp 91010 (by decide) (Or.inl (by decide)) (Or.inl (by decide)))
    (output_reals hc hp 106180 (by decide) (by decide) (by decide) (Or.inl (by decide)))

theorem output_direction_words {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected initial ready final : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial ticks)
    (hCall : selected.indices 120190=1)
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    ∀ slot : ℕ,slot∈[110010,110011,110012,110013,110014,110015] →
      final.indices slot=initial.indices slot ∧
        NLAIndividualMatrixVector.readVector n final.memory (final.indices slot)=
          NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot) := by
  obtain ⟨_,_,_,k,_,hs,_,_,_,_⟩:=NLARootFirstIndividualCall.called_certificate
    n A delta seedProgram p selected initial ticks h hCall
  intro slot hSlot
  have hSlotBounds : 90000 ≤ slot ∧ slot < 118000 ∧ slot < 124000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hSlot
    omega
  have hI:=output_high_indices hc hp slot hSlotBounds.1
    (Or.inl hSlotBounds.2.1) (Or.inl hSlotBounds.2.2)
  refine ⟨hI,?_⟩
  rw [hI]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix n (initial.indices slot) (initial.indices 31)
    initial.memory final.memory (hs slot hSlot).2 (fun a ha=>output_memory hc hp a (Or.inl ha))

end NLARootFirstIndividualPenalty
end
