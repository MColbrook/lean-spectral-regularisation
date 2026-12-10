module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsBasesWork

@[expose] public section

/-! Actual restoration of every cached low metadata word, and publication
of the computed final frontier. No initial cache-value promise is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA NLAUniformMatrixScheduler
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem restore_safe : Safe restoreAssignments := by decide +kernel

theorem restore_low_destinations : restoreAssignments.all (fun a=>decide (destination a < 90000))=true := by
  decide +kernel

theorem restore_high_frame (s : MachineState) (i : ℕ) (hi : 110000 ≤ i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  have hb:=of_decide_eq_true ((List.all_eq_true.mp restore_low_destinations) a ha)
  omega

theorem cache_stable : ∀ entry,entry∈protectedIndices.zipIdx → StableIndex (110940+entry.2) := by
  unfold StableIndex
  decide +kernel

theorem original_cache {initial current : MachineState} (h : Parameters initial current)
    (entry : ℕ×ℕ) (hm : entry∈protectedIndices.zipIdx) :
    current.indices (110940+entry.2)=initial.indices entry.1 :=
  (h.indices _ (cache_stable entry hm)).trans (header_cache initial entry hm)

theorem restore_copy {initial current : MachineState} (h : Parameters initial current)
    (entry : ℕ×ℕ) (hm : entry∈protectedIndices.zipIdx) :
    (run restoreAssignments current).indices entry.1=initial.indices entry.1 := by
  have hMember : Assignment.add entry.1 (110940+entry.2) 110910 ∈ restoreAssignments :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨entry,hm,rfl⟩))
  have he:=run_equations restoreAssignments restore_safe current
    (.add entry.1 (110940+entry.2) 110910) hMember
  change (run restoreAssignments current).indices entry.1=
    (run restoreAssignments current).indices (110940+entry.2)+(run restoreAssignments current).indices 110910 at he
  rw [restore_high_frame current _ (stable_low _ (cache_stable entry hm)),
    restore_high_frame current 110910 (by decide),original_cache h entry hm,h.constants.1,Nat.add_zero] at he
  exact he

theorem restore_frontier {initial current : MachineState} (h : Parameters initial current) :
    (run restoreAssignments current).indices 31=memoryEnd initial := by
  have he:=run_equations restoreAssignments restore_safe current
    (.add 31 110016 110910) (by simp [restoreAssignments])
  change (run restoreAssignments current).indices 31=
    (run restoreAssignments current).indices 110016+(run restoreAssignments current).indices 110910 at he
  rw [restore_high_frame current 110016 (by decide),restore_high_frame current 110910 (by decide),
    h.vector_pointers.2.2.2.2.2.2,h.constants.1,Nat.add_zero] at he
  exact he

theorem restore_metadata {initial current : MachineState} (h : Parameters initial current) :
    (run restoreAssignments current).indices 0=initial.indices 0 ∧
      (run restoreAssignments current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → i≠31 → (run restoreAssignments current).indices i=initial.indices i) := by
  refine ⟨restore_copy h (0,0) (by decide),restore_copy h (4500,21) (by decide),?_⟩
  intro i hi hj h31
  have hm : (i,if i ≤ 30 then i-14 else i-15)∈protectedIndices.zipIdx := by
    interval_cases i <;> first | exact False.elim (h31 rfl) | decide
  exact restore_copy h _ hm

theorem restore_stage {initial current : MachineState} (h : Persistent initial current) :
    ∃ final,ChainExecution [program restoreAssignments] current 24 final ∧ Persistent initial final ∧
      final.indices 0=initial.indices 0 ∧ final.indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
      final.indices 31=memoryEnd initial ∧ final.memory=current.memory ∧ final.registers=current.registers := by
  let final:=run restoreAssignments {current with pc:=0}
  have hProgram:=program_correct restoreAssignments {current with pc:=0} rfl
  have he : execute (program restoreAssignments) 23 {current with pc:=0}=some final := by
    simpa only [assignment_lengths.2.1] using hProgram.1
  obtain ⟨h0,h4500,hMeta⟩:=restore_metadata (h.parameters.pc_transfer 0)
  refine ⟨final,?_,(h.pc_transfer 0).run _ setup_restore_safe,h0,h4500,hMeta,
    restore_frontier (h.parameters.pc_transfer 0),run_memory _ _,run_reals _ _⟩
  exact .cons _ [] current final final 23 0 he hProgram.2.1 (.nil final)

end NLAIndividualAllocatedDirectionsExecution
end
