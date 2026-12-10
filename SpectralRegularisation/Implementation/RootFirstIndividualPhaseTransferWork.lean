module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseOutputWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCurrentPencilWork

@[expose] public section

/-! The actual scratch prefix frame and charged low-register restoration
preserve the entire current seed/reference and exact selector meanings. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend

theorem returned_reference {backend : UniformBackend} {n t F Ab A j directionTicks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial kernel : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks)
    (hk : Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel t F Ab A j z) :
    NLARootLiteralFirstSelection.Reference n A0 delta p (returned kernel) := by
  apply h.reference.transfer _ _ (fun a ha=>returned_memory hk a (Or.inl ha))
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact (returned_values h.dimension hk).1.trans h.dimension.symm
    all_goals exact returned_indices hk _ (by decide) (Or.inl (by decide))
  · rw [returned_metadata hk 31 (by decide) (by decide)]

theorem returned_meanings {backend : UniformBackend} {n t F Ab A j directionTicks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial kernel : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks)
    (hk : Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel t F Ab A j z) :
    NLARootLiteralFirstSelection.SelectorMeaning initial (returned kernel) := by
  have hn : 2 ≤ initial.indices 0 := by rw [h.dimension,←h.parameters.1];exact p.order
  apply NLARootLiteralFirstSelection.selector_meaning_transfer hn (selector_sources h) _
    (returned_reals hk 114000 (by decide) (Or.inl (by decide)))
    (returned_reals hk 114001 (by decide) (Or.inl (by decide)))
    (fun a ha=>returned_memory hk a (Or.inl ha))
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (returned_values h.dimension hk).1.trans h.dimension.symm
  all_goals exact returned_indices hk _ (by decide) (Or.inl (by decide))

theorem returned_parameters {backend : UniformBackend} {n t F Ab A j directionTicks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial kernel : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks)
    (hk : Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel t F Ab A j z) :
    NLARootLiteralFirstSelection.ParameterWords n delta (returned kernel) p :=
  h.parameters.transfer (returned_indices hk 91010 (by decide) (Or.inl (by decide)))
    (returned_reals hk 106180 (by decide) (Or.inl (by decide)))

theorem returned_direction_words {backend : UniformBackend} {n t F Ab A j directionTicks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial kernel : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks)
    (hk : Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
      (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel t F Ab A j z)
    (slot : ℕ) (hs : slot∈[110010,110011,110012,110013,110014,110015]) :
    (returned kernel).indices slot=initial.indices slot ∧
      NLAIndividualMatrixVector.readVector n (returned kernel).memory ((returned kernel).indices slot)=
        NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot) := by
  have hB : 90000 ≤ slot ∧ slot < 127000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    omega
  have hI:=returned_indices hk slot hB.1 (Or.inl hB.2)
  refine ⟨hI,?_⟩
  rw [hI]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix n (initial.indices slot) (initial.indices 31)
    initial.memory (returned kernel).memory (direction_spans h slot hs)
    (fun a ha=>returned_memory hk a (Or.inl ha))

end NLARootFirstIndividualPhase
end
