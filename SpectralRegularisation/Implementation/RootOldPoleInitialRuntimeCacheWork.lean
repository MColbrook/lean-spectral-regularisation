module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeProgramWork

@[expose] public section

/-! Actual private Nat cache and final low ABI publication. This reuses the
reviewed SSA equation method; every cache value is produced by fixed code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLARootOldPoleInitialRuntimeProgram

structure Cache (initial current : MachineState) : Prop where
  zero : current.indices 107690=0
  dimension : current.indices 107600=initial.indices 0
  frontier : current.indices 107631=initial.indices 31
  metadata : ∀ entry,entry∈protectedIndices.zipIdx →
    current.indices (107640+entry.2)=initial.indices entry.1

theorem cache_bounds : (protectedIndices.zipIdx.all (fun entry=>decide
    (107600 ≤ 107640+entry.2 ∧ 107640+entry.2 < 107700 ∧ entry.1 < 107600)))=true := by decide

theorem Cache.transfer {initial current final : MachineState} (h : Cache initial current)
    (hf : ∀ i,107600 ≤ i → i < 107700 → final.indices i=current.indices i) : Cache initial final := by
  refine ⟨(hf _ (by decide) (by decide)).trans h.zero,
    (hf _ (by decide) (by decide)).trans h.dimension,
    (hf _ (by decide) (by decide)).trans h.frontier,?_⟩
  intro entry hm
  have hb:=of_decide_eq_true ((List.all_eq_true.mp cache_bounds) entry hm)
  exact (hf _ hb.1 hb.2.1).trans (h.metadata entry hm)

theorem save_safe : Safe saveAssignments := by decide

theorem save_regions : saveAssignments.all (fun a=>decide
    (107600 ≤ destination a ∧ destination a < 107700))=true := by decide

theorem save_frame (s : MachineState) (i : ℕ) (hi : i < 107600 ∨ 107700 ≤ i) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb:=of_decide_eq_true ((List.all_eq_true.mp save_regions) a ha)
  omega

theorem save_equations (s : MachineState) : ∀ a,a∈saveAssignments →
    (run saveAssignments s).indices (destination a)=value a (run saveAssignments s).indices :=
  run_equations saveAssignments save_safe s

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 107690=0 :=
  save_equations s (.literal 107690 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 107690∈saveAssignments) (hs : source < 107600) :
    (run saveAssignments s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 107690) hm
  change (run saveAssignments s).indices d=(run saveAssignments s).indices source+
    (run saveAssignments s).indices 107690 at he
  rw [save_frame s source (Or.inl hs),save_zero,Nat.add_zero] at he
  exact he

theorem save_cache (s : MachineState) : Cache s (run saveAssignments s) := by
  refine ⟨save_zero s,save_copy s _ _ (by simp [saveAssignments]) (by decide),
    save_copy s _ _ (by simp [saveAssignments]) (by decide),?_⟩
  intro entry hm
  have hb:=of_decide_eq_true ((List.all_eq_true.mp cache_bounds) entry hm)
  apply save_copy s _ _ _ hb.2.2
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨entry,hm,rfl⟩

theorem publish_safe : Safe publishAssignments := by decide

theorem publish_regions : publishAssignments.all (fun a=>decide
    (destination a < 90000 ∧ destination a≠31))=true := by decide

theorem publish_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i ∨ i=31) :
    (run publishAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb:=of_decide_eq_true ((List.all_eq_true.mp publish_regions) a ha)
  omega

theorem publish_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 107690∈publishAssignments) (hs : 90000 ≤ source)
    (hz : s.indices 107690=0) : (run publishAssignments s).indices d=s.indices source := by
  have he:=run_equations publishAssignments publish_safe s (.add d source 107690) hm
  change (run publishAssignments s).indices d=(run publishAssignments s).indices source+
    (run publishAssignments s).indices 107690 at he
  rw [publish_frame s source (Or.inl hs),publish_frame s 107690 (by left;decide),hz,Nat.add_zero] at he
  exact he

theorem publish_values {initial current : MachineState} (h : Cache initial current) :
    (run publishAssignments current).indices 0=initial.indices 0 ∧
      (run publishAssignments current).indices 1=1 ∧
      (run publishAssignments current).indices 15=current.indices 91081 ∧
      (run publishAssignments current).indices 16=current.indices 106160 ∧
      (run publishAssignments current).indices 17=current.indices 91092 ∧
      (run publishAssignments current).indices 18=current.indices 91092 ∧
      (run publishAssignments current).indices 19=current.indices 91088 ∧
      (run publishAssignments current).indices 20=current.indices 91089 ∧
      (run publishAssignments current).indices 21=current.indices 106400 := by
  refine ⟨(publish_copy current _ _ (by simp [publishAssignments]) (by decide) h.zero).trans h.dimension,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact run_equations publishAssignments publish_safe current (.literal 1 1) (by simp [publishAssignments])
  all_goals exact publish_copy current _ _ (by simp [publishAssignments]) (by decide) h.zero

theorem publish_metadata {initial current : MachineState} (h : Cache initial current)
    (i : ℕ) (hi : i∈protectedIndices) : (run publishAssignments current).indices i=initial.indices i := by
  obtain ⟨entry,hm,he⟩ : ∃ entry,entry∈protectedIndices.zipIdx ∧ entry.1=i := by
    simp only [protectedIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [protectedIndices]
  have hb:=of_decide_eq_true ((List.all_eq_true.mp cache_bounds) entry hm)
  apply Eq.trans _ (he ▸ h.metadata entry hm)
  apply publish_copy current i (107640+entry.2) _ (by omega) h.zero
  have hw:Assignment.add entry.1 (107640+entry.2) 107690∈publishAssignments :=
    List.mem_append_right _ (List.mem_map.mpr ⟨entry,hm,rfl⟩)
  simpa only [he] using hw

end NLARootOldPoleInitialRuntimeCache
end
