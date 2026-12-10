module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedCacheWork

@[expose] public section

/-! Complete outer allocation frames and exact borrowed-kernel ABI values.
No low matrix metadata is required to survive a kernel; the actual cached
metadata is restored by the final ordinary assignments. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache

def StableIndex (i : ℕ) : Prop :=
  90000 ≤ i ∧ (i < 103000 ∨ 105000 ≤ i) ∧ i ≠ 91088 ∧ i ≠ 91089 ∧ i ≠ 91090 ∧ i ≠ 91091

structure Frame (lower upper : ℕ) (initial final : MachineState) : Prop where
  memory : ∀ a,a < lower ∨ upper ≤ a → final.memory a=initial.memory a
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → final.registers i=initial.registers i

theorem Frame.refl (lower upper : ℕ) (s : MachineState) : Frame lower upper s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.trans {lower upper : ℕ} {initial middle final : MachineState}
    (h : Frame lower upper initial middle) (k : Frame lower upper middle final) :
    Frame lower upper initial final :=
  ⟨fun a ha => (k.memory a ha).trans (h.memory a ha),
    fun i hi => (k.indices i hi).trans (h.indices i hi),
    fun i hi => (k.reals i hi).trans (h.reals i hi)⟩

theorem Frame.pc_transfer {lower upper : ℕ} {initial final : MachineState}
    (h : Frame lower upper initial final) (inputPC outputPC : ℕ) :
    Frame lower upper {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.memory,h.indices,h.reals⟩

theorem Frame.of_kernel {lower upper start finish : ℕ} {initial final : MachineState}
    (hs : lower ≤ start) (he : finish ≤ upper)
    (hm : ∀ a,a < start ∨ finish ≤ a → final.memory a=initial.memory a)
    (hi : ∀ i,StableIndex i → final.indices i=initial.indices i)
    (hr : ∀ i,79 ≤ i → final.registers i=initial.registers i) :
    Frame lower upper initial final :=
  ⟨fun a ha => hm a (by rcases ha with ha|ha;exact Or.inl (lt_of_lt_of_le ha hs);exact Or.inr (le_trans he ha)),hi,hr⟩

theorem ssa_frame (lower upper : ℕ) (args : List Assignment) (s : MachineState)
    (ha : args  ∈  [saveAssignments,yTransposeAssignments,yCopyAssignments,rowsAssignments,
      xTransposeAssignments,restoreAssignments]) : Frame lower upper s (run args s) := by
  have hw : ∀ a,a  ∈  args → ¬StableIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold StableIndex <;> decide
  refine ⟨?_,?_,?_⟩
  · intro a _;exact congrFun (run_memory args s) a
  · intro i hi
    apply run_index_outside
    intro a ha he
    exact hw a ha (he ▸ hi)
  · intro i _;exact congrFun (run_reals args s) i

theorem first_transpose_values (initial : MachineState) (n front : ℕ)
    (hn : initial.indices 0=n) (hb : initial.indices 31=front) :
    (run saveAssignments initial).indices 3200=n ∧
    (run saveAssignments initial).indices 3201=n ∧
    (run saveAssignments initial).indices 3202=initial.indices 91084 ∧
    (run saveAssignments initial).indices 3203=front := by
  have hc:=save_cache initial
  have hs:=save_storage initial n front hn hb
  have E:=save_equations initial
  constructor
  · simpa only [destination,value,hc.count,hc.zero,hn,Nat.add_zero] using
      E (.add 3200 104000 104090) (by simp [saveAssignments])
  constructor
  · simpa only [destination,value,hc.count,hc.zero,hn,Nat.add_zero] using
      E (.add 3201 104000 104090) (by simp [saveAssignments])
  constructor
  · simpa only [destination,value,hc.x_source,hc.zero,Nat.add_zero] using
      E (.add 3202 91084 104090) (by simp [saveAssignments])
  · simpa only [destination,value,hs.source_transpose,hc.zero,Nat.add_zero] using
      E (.add 3203 104161 104090) (by simp [saveAssignments])

theorem y_transpose_values {n front : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n front s) :
    (run yTransposeAssignments s).indices 3200=n ∧
    (run yTransposeAssignments s).indices 3201=n ∧
    (run yTransposeAssignments s).indices 3202=initial.indices 91085 ∧
    (run yTransposeAssignments s).indices 3203=front+6*(n*n) := by
  simp [yTransposeAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,h.y_source,k.right]

theorem y_copy_values {n front : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n front s) :
    (run yCopyAssignments s).indices 3200=n ∧
    (run yCopyAssignments s).indices 3201=n ∧
    (run yCopyAssignments s).indices 3202=front+6*(n*n) ∧
    (run yCopyAssignments s).indices 3203=front+4*(n*n) := by
  simp [yCopyAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,k.right,k.dual]

theorem rows_values {n front : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n front s) :
    (run rowsAssignments s).indices 103020=n ∧
    (run rowsAssignments s).indices 103021=front ∧
    (run rowsAssignments s).indices 103022=front+2*(n*n) ∧
    (run rowsAssignments s).indices 103023=front+4*(n*n) ∧
    (run rowsAssignments s).indices 103024=front+8*(n*n) := by
  simp [rowsAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,
    k.source_transpose,k.normalized_transpose,k.dual,k.factors]

theorem final_transpose_values {n front : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n front s) :
    (run xTransposeAssignments s).indices 3200=n ∧
    (run xTransposeAssignments s).indices 3201=n ∧
    (run xTransposeAssignments s).indices 3202=front+2*(n*n) ∧
    (run xTransposeAssignments s).indices 3203=front+6*(n*n) := by
  simp [xTransposeAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,
    k.normalized_transpose,k.right]

theorem restore_safe : NLANaturalIndexSSA.Safe restoreAssignments := by decide

theorem restore_destination_bound : restoreAssignments.all
    (fun a => decide (destination a < 104000))=true := by decide

theorem restore_index_frame (s : MachineState) (i : ℕ) (hi : 104000 ≤ i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a < 104000 :=
    of_decide_eq_true ((List.all_eq_true.mp restore_destination_bound) a ha)
  omega

theorem restore_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104090  ∈  restoreAssignments)
    (hs : 104000 ≤ source) (hz : s.indices 104090=0) :
    (run restoreAssignments s).indices d=s.indices source := by
  have he:=NLANaturalIndexSSA.run_equations restoreAssignments restore_safe s
    (.add d source 104090) hm
  change (run restoreAssignments s).indices d=(run restoreAssignments s).indices source+
    (run restoreAssignments s).indices 104090 at he
  rw [restore_index_frame s source hs,restore_index_frame s 104090 (by decide),hz,Nat.add_zero] at he
  exact he

theorem restore_values (initial s : MachineState) (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 4500=initial.indices 4500 ∧
    (run restoreAssignments s).indices 31=s.indices 104166 ∧
    (run restoreAssignments s).indices 91088=s.indices 104164 ∧
    (run restoreAssignments s).indices 91089=s.indices 104163 ∧
    (run restoreAssignments s).indices 91090=s.indices 104165 ∧
    (run restoreAssignments s).indices 91091=s.indices 104166 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.count
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.precision
  · exact restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero
  · exact restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero
  · exact restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero
  · exact restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero
  · exact restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero

theorem restore_metadata (initial s : MachineState) (h : Cache initial s)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i ≠ 31) :
    (run restoreAssignments s).indices i=initial.indices i := by
  have hm:=h.metadata i hi hj
  apply Eq.trans _ hm
  apply restore_copy s i (104000+i) _ (by omega) h.zero
  interval_cases i <;> first | omega | simp [restoreAssignments]

end NLARootSeedColumnNormalizationAllocatedState
end
