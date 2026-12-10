module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorInitializationDataWork

@[expose] public section

/-! Actual original-word saves. In particular every temporary116xxx
field is saved before any conjugation kernel is called; its old value
is arbitrary and will be restored by the final factor return program. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorSave
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData

theorem Saved.transfer {initial before after : MachineState} (h : Saved initial before)
    (hi : ∀ i,SavedIndex i → after.indices i=before.indices i) : Saved initial after :=
  ⟨(hi 119000 (by unfold SavedIndex;decide)).trans h.rows,
    (hi 119001 (by unfold SavedIndex;decide)).trans h.width,
    (hi 119010 (by unfold SavedIndex;decide)).trans h.source,
    (hi 119031 (by unfold SavedIndex;decide)).trans h.old_frontier,
    (hi 119045 (by unfold SavedIndex;decide)).trans h.bits,
    (hi 119093 (by unfold SavedIndex;decide)).trans h.zero,
    (hi 119094 (by unfold SavedIndex;decide)).trans h.one,
    (hi 119095 (by unfold SavedIndex;decide)).trans h.two,
    (hi 119096 (by unfold SavedIndex;decide)).trans h.four,
    (hi 119097 (by unfold SavedIndex;decide)).trans h.twelve,
    (hi 119098 (by unfold SavedIndex;decide)).trans h.twenty,
    (hi 119099 (by unfold SavedIndex;decide)).trans h.sixteen,
    (hi 119100 (by unfold SavedIndex;decide)).trans h.oneTwentyEight,
    fun i hlo hhi=>(hi _ (by unfold SavedIndex;omega)).trans (h.metadata i hlo hhi),
    fun i hlo hhi=>(hi _ (by unfold SavedIndex;omega)).trans (h.conjugate_shadow i hlo hhi)⟩

theorem Counters.transfer {before after : MachineState} {j q : ℕ} (h : Counters j q before)
    (hi : ∀ i,i=119016 ∨ i=119018 → after.indices i=before.indices i) : Counters j q after :=
  ⟨(hi _ (Or.inl rfl)).trans h.column,(hi _ (Or.inr rfl)).trans h.active⟩

theorem save_safe : NLANaturalIndexSSA.Safe saveAssignments := by decide

theorem save_low (s : MachineState) (i : ℕ) (hi : i < 119000) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈saveAssignments,119000 <= destination a := by decide
  intro a ha he
  have h:=hd a ha
  omega

theorem save_equations (s : MachineState) : ∀ a∈saveAssignments,
    (run saveAssignments s).indices (destination a)=value a (run saveAssignments s).indices :=
  NLANaturalIndexSSA.run_equations saveAssignments save_safe s

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 119093=0 :=
  save_equations s (.literal 119093 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (target source : ℕ)
    (ha : Assignment.add target source 119093∈saveAssignments) (hs : source < 119000) :
    (run saveAssignments s).indices target=s.indices source := by
  have h:=save_equations s (.add target source 119093) ha
  change (run saveAssignments s).indices target=
    (run saveAssignments s).indices source+(run saveAssignments s).indices 119093 at h
  rwa [save_low s source hs,save_zero,Nat.add_zero] at h

theorem save_saved (initial : MachineState) : Saved initial (run saveAssignments initial) := by
  refine ⟨save_copy initial 119000 0 (by simp [saveAssignments]) (by decide),
    save_copy initial 119001 1 (by simp [saveAssignments]) (by decide),
    save_copy initial 119010 15 (by simp [saveAssignments]) (by decide),
    save_copy initial 119031 31 (by simp [saveAssignments]) (by decide),
    save_copy initial 119045 4500 (by simp [saveAssignments]) (by decide),
    save_equations initial (.literal 119093 0) (by simp [saveAssignments]),
    save_equations initial (.literal 119094 1) (by simp [saveAssignments]),
    save_equations initial (.literal 119095 2) (by simp [saveAssignments]),
    save_equations initial (.literal 119096 4) (by simp [saveAssignments]),
    save_equations initial (.literal 119097 12) (by simp [saveAssignments]),
    save_equations initial (.literal 119098 20) (by simp [saveAssignments]),
    save_equations initial (.literal 119099 16) (by simp [saveAssignments]),
    save_equations initial (.literal 119100 128) (by simp [saveAssignments]),?_,?_⟩
  · intro i hlo hhi
    apply save_copy initial (119119+(i-19)) i
    · interval_cases i <;> simp [saveAssignments]
    · omega
  · intro i hlo hhi
    apply save_copy initial (119160+(i-116060)) i
    · interval_cases i <;> simp [saveAssignments]
    · omega

theorem save_counters (initial : MachineState) : Counters 0 0 (run saveAssignments initial) :=
  ⟨save_equations initial (.literal 119016 0) (by simp [saveAssignments]),
    save_equations initial (.literal 119018 0) (by simp [saveAssignments])⟩

theorem save_indices (initial : MachineState) (i : ℕ) (hi : 59700 <= i)
    (ho : i < 119000 ∨ 119200 <= i) : (run saveAssignments initial).indices i=initial.indices i := by
  apply run_index_outside
  have hd : ∀ a∈saveAssignments,119000 <= destination a ∧ destination a < 119200 := by decide
  intro a ha he
  have h:=hd a ha
  omega

end NLALocalIterationLowNumeratorSave
end
