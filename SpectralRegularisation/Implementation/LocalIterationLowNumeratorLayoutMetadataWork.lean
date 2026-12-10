module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorInitializationDataWork

@[expose] public section

/-! Exact SSA layout equations and ordinary Nat frames. The raw initial
program computes every pointer; layout facts are never supplied to it. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorLayoutMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData

theorem Layout.transfer {d r F : ℕ} {before after : MachineState} (h : Layout d r F before)
    (hi : ∀ i,LayoutIndex i → after.indices i=before.indices i) : Layout d r F after :=
  ⟨(hi 119002 (by unfold LayoutIndex;decide)).trans h.dr,
    (hi 119003 (by unfold LayoutIndex;decide)).trans h.square,
    (hi 119004 (by unfold LayoutIndex;decide)).trans h.twiceDR,
    (hi 119005 (by unfold LayoutIndex;decide)).trans h.twiceSquare,
    (hi 119006 (by unfold LayoutIndex;decide)).trans h.twiceRows,
    (hi 119007 (by unfold LayoutIndex;decide)).trans h.twiceWidth,
    (hi 119008 (by unfold LayoutIndex;decide)).trans h.fourRows,
    (hi 119013 (by unfold LayoutIndex;decide)).trans h.output_reserve,
    (hi 119020 (by unfold LayoutIndex;decide)).trans h.basis_star,
    (hi 119021 (by unfold LayoutIndex;decide)).trans h.coefficient_star,
    (hi 119022 (by unfold LayoutIndex;decide)).trans h.norms,
    (hi 119023 (by unfold LayoutIndex;decide)).trans h.input,
    (hi 119024 (by unfold LayoutIndex;decide)).trans h.projection,
    (hi 119025 (by unfold LayoutIndex;decide)).trans h.transpose_buffer,
    (hi 119026 (by unfold LayoutIndex;decide)).trans h.basis_plain,
    (hi 119027 (by unfold LayoutIndex;decide)).trans h.sum_vector,
    (hi 119028 (by unfold LayoutIndex;decide)).trans h.residual,
    (hi 119029 (by unfold LayoutIndex;decide)).trans h.normalized,
    (hi 119030 (by unfold LayoutIndex;decide)).trans h.normalized_star,
    (hi 119032 (by unfold LayoutIndex;decide)).trans h.coefficient_temp_star,
    (hi 119033 (by unfold LayoutIndex;decide)).trans h.square_adj_buffer,
    (hi 119034 (by unfold LayoutIndex;decide)).trans h.coefficient_plain,
    (hi 119035 (by unfold LayoutIndex;decide)).trans h.compact_basis_star,
    (hi 119036 (by unfold LayoutIndex;decide)).trans h.compact_coefficients,
    (hi 119037 (by unfold LayoutIndex;decide)).trans h.compact_norms,
    (hi 119038 (by unfold LayoutIndex;decide)).trans h.final_adj_buffer,
    (hi 119040 (by unfold LayoutIndex;decide)).trans h.final_basis,
    (hi 119041 (by unfold LayoutIndex;decide)).trans h.workspace_end,
    (hi 119039 (by unfold LayoutIndex;decide)).trans h.frontier,
    (hi 119102 (by unfold LayoutIndex;decide)).trans h.arena_count⟩

theorem layout_safe : NLANaturalIndexSSA.Safe layoutAssignments := by decide

theorem layout_equations (s : MachineState) : ∀ a∈layoutAssignments,
    (run layoutAssignments s).indices (destination a)=value a (run layoutAssignments s).indices :=
  NLANaturalIndexSSA.run_equations layoutAssignments layout_safe s

theorem layout_saved_index (s : MachineState) (i : ℕ) (hi : SavedIndex i) :
    (run layoutAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈layoutAssignments,¬SavedIndex (destination a) := by unfold SavedIndex;decide
  intro a ha he
  exact (hd a ha) (he ▸ hi)

theorem layout_counter_index (s : MachineState) (i : ℕ) (hi : i=119016 ∨ i=119018) :
    (run layoutAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [layoutAssignments,destination]
  omega

theorem layout_indices (initial : MachineState) (i : ℕ) (hi : 59700 <= i)
    (ho : i < 119000 ∨ 119200 <= i) : (run layoutAssignments initial).indices i=initial.indices i := by
  apply run_index_outside
  have hd : ∀ a∈layoutAssignments,119000 <= destination a ∧ destination a < 119200 := by decide
  intro a ha he
  have h:=hd a ha
  omega

end NLALocalIterationLowNumeratorLayoutMetadata
end
