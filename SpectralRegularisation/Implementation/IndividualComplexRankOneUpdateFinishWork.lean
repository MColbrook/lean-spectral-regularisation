module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdatePersistentWork

@[expose] public section

/-! The actual return code restores every saved low/shared high ABI word.
All final high metadata is preserved, including the two reused kernels'
private ranges; restoration is proved from the saved actual input values. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAUniformMatrixScheduler NLAIndividualComplexRankOneUpdateCode
  NLAIndividualComplexRankOneUpdateState

theorem finish_safe : Safe finishAssignments := by decide +kernel

theorem saved_map_fst : savedIndices.zipIdx.map Prod.fst=savedIndices := by decide +kernel

theorem shared_saved (i : ℕ) (hi : SharedIndex i) : i∈savedIndices := by
  unfold SharedIndex at hi
  rcases hi with rfl|rfl|hi|hi
  · simp [savedIndices]
  · simp [savedIndices]
  · have hm : i∈(List.range 100).map (106200+·) :=
      List.mem_map.mpr ⟨i-106200,List.mem_range.mpr (by omega),by omega⟩
    simp only [savedIndices,List.mem_append]
    tauto
  · have hm : i∈(List.range 100).map (112200+·) :=
      List.mem_map.mpr ⟨i-112200,List.mem_range.mpr (by omega),by omega⟩
    simp only [savedIndices,List.mem_append]
    tauto

theorem saved_entry (i : ℕ) (hi : i∈savedIndices) :
    ∃ entry : ℕ×ℕ,entry∈savedIndices.zipIdx ∧ entry.1=i := by
  have hm : i∈savedIndices.zipIdx.map Prod.fst := by rw [saved_map_fst];exact hi
  obtain ⟨entry,he,hValue⟩:=List.mem_map.mp hm
  exact ⟨entry,he,hValue⟩

theorem finish_write_regions : finishAssignments.all (fun a=>decide
    (destination a < 111000 ∨ 112000 ≤ destination a))=true := by decide +kernel

theorem finish_private_frame (current : MachineState) (i : ℕ) (hi : 111000 ≤ i) (hj : i < 112000) :
    (run finishAssignments current).indices i=current.indices i := by
  apply run_index_outside
  intro a ha he
  have hb:=of_decide_eq_true ((List.all_eq_true.mp finish_write_regions) a ha)
  omega

theorem finish_copy {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) (entry : ℕ×ℕ) (hm : entry∈savedIndices.zipIdx) :
    (run finishAssignments current).indices entry.1=initial.indices entry.1 := by
  have hMember : Assignment.add entry.1 (111500+entry.2) 111900 ∈ finishAssignments :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨entry,hm,rfl⟩))
  have he:=run_equations finishAssignments finish_safe current
    (.add entry.1 (111500+entry.2) 111900) hMember
  change (run finishAssignments current).indices entry.1=
    (run finishAssignments current).indices (111500+entry.2)+
      (run finishAssignments current).indices 111900 at he
  have hb:=cache_range entry hm
  rw [finish_private_frame current (111500+entry.2) (by omega) (by omega),
    finish_private_frame current 111900 (by decide) (by decide),
    h.cache entry hm,h.constants.1,Nat.add_zero] at he
  exact he

theorem finish_frontier {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) :
    (run finishAssignments current).indices 31=endPointer q R (initial.indices 0) (initial.indices 31) := by
  have he:=run_equations finishAssignments finish_safe current
    (.add 31 111016 111900) (by simp [finishAssignments])
  change (run finishAssignments current).indices 31=
    (run finishAssignments current).indices 111016+(run finishAssignments current).indices 111900 at he
  rw [finish_private_frame current 111016 (by decide) (by decide),
    finish_private_frame current 111900 (by decide) (by decide),
    h.pointers.2.2.2.2.1,h.constants.1,Nat.add_zero] at he
  exact he

theorem finish_metadata {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) :
    (run finishAssignments current).indices 0=initial.indices 0 ∧
      (run finishAssignments current).indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → i≠31 →
        (run finishAssignments current).indices i=initial.indices i) := by
  refine ⟨finish_copy h (0,0) (by decide +kernel),
    finish_copy h (4500,21) (by decide +kernel),?_⟩
  intro i hi hj h31
  have hm : (i,if i ≤ 30 then i-14 else i-15)∈savedIndices.zipIdx := by
    interval_cases i <;> first | exact False.elim (h31 rfl) | decide +kernel
  exact finish_copy h _ hm

theorem finish_stage {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current) :
    ∃ final,ChainExecution [program finishAssignments] current 226 final ∧
      Persistent q R initial final ∧ final.indices 0=initial.indices 0 ∧
      final.indices 4500=initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
      final.indices 31=endPointer q R (initial.indices 0) (initial.indices 31) ∧
      (∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → final.indices i=initial.indices i) ∧
      final.memory=current.memory ∧ final.registers=current.registers := by
  classical
  let final:=run finishAssignments {current with pc:=0}
  have hProgram:=program_correct finishAssignments {current with pc:=0} rfl
  have he : execute (program finishAssignments) 225 {current with pc:=0}=some final := by
    simpa only [(assignment_lengths q R).2.2.2.2.2.2] using hProgram.1
  have hFinal : Persistent q R initial final := (h.pc_transfer 0).run _ setup_finish_safe
  obtain ⟨h0,hBits,hMetadata⟩:=finish_metadata (h.parameters.pc_transfer 0)
  refine ⟨final,?_,hFinal,h0,hBits,hMetadata,finish_frontier (h.parameters.pc_transfer 0),?_,
    run_memory _ _,run_reals _ _⟩
  · exact .cons _ [] current final final 225 0 he hProgram.2.1 (.nil final)
  · intro i hi ho
    by_cases hs : SharedIndex i
    · obtain ⟨entry,hm,hValue⟩:=saved_entry i (shared_saved i hs)
      simpa only [hValue] using finish_copy (h.parameters.pc_transfer 0) entry hm
    · exact hFinal.high i hi ho hs

end NLAIndividualComplexRankOneUpdateExecution
end
