module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsCacheWork

@[expose] public section

/-! Full arena/high/REAL8 frames and exact borrowed-kernel ABI values.
The original low matrix metadata is saved and actually restored. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleDirectionProductsProgram NLARootOldPoleDirectionProductsCache

def StableIndex (i : ℕ) : Prop := 90000 ≤ i ∧ (i < 104000 ∨ 105000 ≤ i) ∧
  i ≠ 91094 ∧ i ≠ 91095 ∧ i ≠ 91096

structure Frame (lower upper : ℕ) (initial final : MachineState) : Prop where
  memory : ∀ a,a < lower ∨ upper ≤ a → final.memory a=initial.memory a
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,8 ≤ i → final.registers i=initial.registers i

theorem Frame.trans {lower upper : ℕ} {initial middle final : MachineState}
    (h : Frame lower upper initial middle) (k : Frame lower upper middle final) :
    Frame lower upper initial final :=
  ⟨fun a ha => (k.memory a ha).trans (h.memory a ha),
    fun i hi => (k.indices i hi).trans (h.indices i hi),
    fun i hi => (k.reals i hi).trans (h.reals i hi)⟩

theorem Frame.of_kernel {lower upper start finish : ℕ} {initial final : MachineState}
    (hs : lower ≤ start) (he : finish ≤ upper)
    (hm : ∀ a,a < start ∨ finish ≤ a → final.memory a=initial.memory a)
    (hi : ∀ i,StableIndex i → final.indices i=initial.indices i)
    (hr : ∀ i,8 ≤ i → final.registers i=initial.registers i) : Frame lower upper initial final :=
  ⟨fun a ha => hm a (by rcases ha with ha|ha;exact Or.inl (lt_of_lt_of_le ha hs);exact Or.inr (le_trans he ha)),hi,hr⟩

theorem ssa_frame (lower upper : ℕ) (args : List Assignment) (s : MachineState)
    (ha : args ∈ [saveAssignments,uAssignments,rowAssignments,restoreAssignments]) : Frame lower upper s (run args s) := by
  have hw : ∀ a,a ∈ args → ¬StableIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> unfold StableIndex <;> decide
  refine ⟨fun a _ => congrFun (run_memory args s) a,?_,fun i _ => congrFun (run_reals args s) i⟩
  intro i hi
  apply run_index_outside
  intro a ha he
  exact hw a ha (he ▸ hi)

theorem first_transpose_values (initial : MachineState) :
    (run saveAssignments initial).indices 3200=initial.indices 0 ∧
    (run saveAssignments initial).indices 3201=initial.indices 0 ∧
    (run saveAssignments initial).indices 3202=initial.indices 91089 ∧
    (run saveAssignments initial).indices 3203=initial.indices 31 := by
  have hc:=save_cache initial
  have E:=save_equations initial
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [destination,value,hc.count,hc.zero,Nat.add_zero] using
      E (.add 3200 104800 104890) (by simp [saveAssignments])
  · simpa only [destination,value,hc.count,hc.zero,Nat.add_zero] using
      E (.add 3201 104800 104890) (by simp [saveAssignments])
  · simpa only [destination,value,hc.y_source,hc.zero,Nat.add_zero] using
      E (.add 3202 91089 104890) (by simp [saveAssignments])
  · simpa only [destination,value,hc.transpose,hc.zero,Nat.add_zero] using
      E (.add 3203 104861 104890) (by simp [saveAssignments])

theorem u_values {initial s : MachineState} (h : Cache initial s) :
    (run uAssignments s).indices 47000=initial.indices 0 ∧
    (run uAssignments s).indices 47001=1 ∧
    (run uAssignments s).indices 47002=initial.indices 91088 ∧
    (run uAssignments s).indices 47003=initial.indices 91092 ∧
    (run uAssignments s).indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0) := by
  simp [uAssignments,run,applyAssignment,destination,value,h.count,h.one,h.zero,h.x_source,h.q_source,h.u]

theorem row_values {initial s : MachineState} (h : Cache initial s) :
    (run rowAssignments s).indices 47000=initial.indices 0 ∧
    (run rowAssignments s).indices 47001=1 ∧
    (run rowAssignments s).indices 47002=initial.indices 31 ∧
    (run rowAssignments s).indices 47003=initial.indices 91092 ∧
    (run rowAssignments s).indices 47004=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 := by
  simp [rowAssignments,run,applyAssignment,destination,value,h.count,h.one,h.zero,h.transpose,h.q_source,h.row]

theorem restore_safe : NLANaturalIndexSSA.Safe restoreAssignments := by decide

theorem restore_bound : restoreAssignments.all (fun a => decide (destination a < 104000))=true := by decide

theorem restore_high (s : MachineState) (i : ℕ) (hi : 104000 ≤ i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a < 104000 := of_decide_eq_true ((List.all_eq_true.mp restore_bound) a ha)
  omega

theorem restore_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104890 ∈ restoreAssignments)
    (hs : 104000 ≤ source) (hz : s.indices 104890=0) :
    (run restoreAssignments s).indices d=s.indices source := by
  have he:=NLANaturalIndexSSA.run_equations restoreAssignments restore_safe s (.add d source 104890) hm
  change (run restoreAssignments s).indices d=(run restoreAssignments s).indices source+
    (run restoreAssignments s).indices 104890 at he
  rw [restore_high s source hs,restore_high s 104890 (by decide),hz,Nat.add_zero] at he
  exact he

theorem restore_values (initial s : MachineState) (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 4500=initial.indices 4500 ∧
    (run restoreAssignments s).indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ∧
    (run restoreAssignments s).indices 91094=initial.indices 31+2*(initial.indices 0*initial.indices 0) ∧
    (run restoreAssignments s).indices 91095=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
    (run restoreAssignments s).indices 91096=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.count
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.precision
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.frontier
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.u
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.row
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.frontier

theorem restore_metadata (initial s : MachineState) (h : Cache initial s)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i ≠ 31) :
    (run restoreAssignments s).indices i=initial.indices i := by
  apply Eq.trans _ (h.metadata i hi hj)
  apply restore_copy s i (104800+i) _ (by omega) h.zero
  interval_cases i <;> first | omega | simp [restoreAssignments]

end NLARootOldPoleDirectionProductsState
end
