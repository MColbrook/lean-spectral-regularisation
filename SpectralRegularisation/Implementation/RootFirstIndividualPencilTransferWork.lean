module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilGeometryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilCoordinatesWork

@[expose] public section

/-! Reattach current seed/reference,selector and paper-parameter meanings
through actual pair scratch,using only its produced prefix frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

theorem penalty_selector_sources {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks) :
    NLAIndividualReferenceSelectorFrontData.SourcesBefore initial := by
  obtain ⟨h0,h1,h2⟩:=NLARootFirstIndividualPenalty.input_selector_sources h.direction
  rw [h.direction.dimension] at h0 h1 h2
  have hI (i : ℕ) (hi : i∈[114001,114002,114003]) : initial.indices i=directions.indices i :=
    h.high_indices i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
  refine ⟨?_,?_,?_⟩
  · rw [hI 114001 (by decide),h.dimension,h.frontier]
    omega
  · rw [hI 114002 (by decide),h.dimension,h.frontier]
    omega
  · rw [hI 114003 (by decide),h.dimension,h.frontier]
    omega

theorem returned_reference {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks) :
    NLARootLiteralFirstSelection.Reference n A delta p (returned kernel) := by
  apply h.reference.transfer _ _ (fun a ha=>returned_memory hc hp a (Or.inl ha))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact (returned_values h.dimension hc hp).1.trans h.dimension.symm
    all_goals exact returned_indices hc hp _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  · exact returned_growth h.dimension hc hp

theorem returned_meanings {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks) :
    NLARootLiteralFirstSelection.SelectorMeaning initial (returned kernel) := by
  have hn : 2 ≤ initial.indices 0 := by
    rw [h.dimension,←h.direction.first_selection.parameter_n]
    exact p.order
  apply NLARootLiteralFirstSelection.selector_meaning_transfer hn (penalty_selector_sources h) _
    (returned_reals hc hp 114000 (by decide) (Or.inl (by decide)))
    (returned_reals hc hp 114001 (by decide) (Or.inl (by decide)))
    (fun a ha=>returned_memory hc hp a (Or.inl ha))
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (returned_values h.dimension hc hp).1.trans h.dimension.symm
  all_goals exact returned_indices hc hp _ (by decide) (Or.inl (by decide)) (Or.inl (by decide))

theorem returned_parameters {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks) :
    NLARootLiteralFirstSelection.ParameterWords n delta (returned kernel) p :=
  h.parameters.transfer
    (returned_indices hc hp 91010 (by decide) (Or.inl (by decide)) (Or.inl (by decide)))
    (returned_reals hc hp 106180 (by decide) (Or.inl (by decide)))

theorem returned_direction_words {n pairTicks ticks : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial conjugated kernel : MachineState}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel pairTicks)
    (slot : ℕ) (hs : slot∈[110010,110011,110012,110013,110014,110015]) :
    (returned kernel).indices slot=initial.indices slot ∧
      NLAIndividualMatrixVector.readVector n (returned kernel).memory ((returned kernel).indices slot)=
        NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot) := by
  have hBounds : 90000 ≤ slot ∧ slot < 116060 ∧ slot < 126000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    omega
  have hI:=returned_indices hc hp slot hBounds.1 (Or.inl hBounds.2.1) (Or.inl hBounds.2.2)
  refine ⟨hI,?_⟩
  rw [hI]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix n (initial.indices slot) (initial.indices 31)
    initial.memory (returned kernel).memory (penalty_direction_spans h slot hs)
    (fun a ha=>returned_memory hc hp a (Or.inl ha))

end NLARootFirstIndividualPencil
end
