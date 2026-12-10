module

public import SpectralRegularisation.Implementation.RootSeedTriangularCacheWork
public import SpectralRegularisation.Implementation.RootSeedTriangularViewsWork

@[expose] public section

/-! Allocation and unchanged-state facts used to join the actual kernels.
The public frame records only the reserved scratch ranges and six output
pointers; the stronger internal frame protects cached matrix metadata. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedTriangularProgram NLARootSeedTriangularCache

def StableIndex (i : ℕ) : Prop := 90000 ≤ i ∧ (i < 92000 ∨ 93000 ≤ i) ∧
  (i < 94000 ∨ 96000 ≤ i) ∧ i ≠ 91061 ∧ i ≠ 91062 ∧ i ≠ 91063 ∧
  i ≠ 91064 ∧ i ≠ 91065 ∧ i ≠ 91066

def ProtectedIndex (i : ℕ) : Prop := 94000 ≤ i ∧ (i < 94600 ∨ 94700 ≤ i)

structure Frame (lower upper : ℕ) (initial final : MachineState) : Prop where
  memory : ∀ a,a < lower ∨ upper ≤ a → final.memory a=initial.memory a
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i=initial.registers i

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
    Frame lower upper {initial with pc:=inputPC} {final with pc:=outputPC} := ⟨h.memory,h.indices,h.reals⟩

theorem Frame.of_kernel {lower upper start finish : ℕ} {initial final : MachineState}
    (hs : lower ≤ start) (he : finish ≤ upper)
    (hm : ∀ a,a < start ∨ finish ≤ a → final.memory a=initial.memory a)
    (hi : ∀ i,StableIndex i → final.indices i=initial.indices i)
    (hr : ∀ i,200 ≤ i → final.registers i=initial.registers i) :
    Frame lower upper initial final :=
  ⟨fun a ha => hm a (by rcases ha with ha|ha;exact Or.inl (lt_of_lt_of_le ha hs);exact Or.inr (le_trans he ha)),hi,hr⟩

theorem Cache.protected_transfer {initial s t : MachineState} (h : Cache initial s)
    (hi : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Cache initial t := by
  apply h.transfer
  intro i hi'
  have hp : ∀ j,j ∈ savedIndices → ProtectedIndex j := by
    unfold savedIndices ProtectedIndex
    decide
  exact hi i (hp i hi')

structure Storage (n output base : ℕ) (s : MachineState) : Prop where
  transposed : s.indices 94161=output
  unitary : s.indices 94163=base
  dual : s.indices 94164=base+2*(n*n)
  intermediate : s.indices 94167=base+4*(n*n)
  triangular : s.indices 94165=base+6*(n*n)
  frontier : s.indices 94166=base+8*(n*n)

theorem Storage.transfer {n output base : ℕ} {s t : MachineState} (h : Storage n output base s)
    (hi : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Storage n output base t := by
  constructor
  · rw [hi 94161 (by unfold ProtectedIndex;decide)];exact h.transposed
  · rw [hi 94163 (by unfold ProtectedIndex;decide)];exact h.unitary
  · rw [hi 94164 (by unfold ProtectedIndex;decide)];exact h.dual
  · rw [hi 94167 (by unfold ProtectedIndex;decide)];exact h.intermediate
  · rw [hi 94165 (by unfold ProtectedIndex;decide)];exact h.triangular
  · rw [hi 94166 (by unfold ProtectedIndex;decide)];exact h.frontier

theorem Storage.pc_transfer {n output base : ℕ} {s : MachineState}
    (h : Storage n output base s) (pc : ℕ) : Storage n output base {s with pc:=pc} := ⟨
  h.transposed,h.unitary,h.dual,h.intermediate,h.triangular,h.frontier⟩

theorem setters_protected (args : List Assignment)
    (hArgs : args ∈ [conjugateAssignments,rowsAssignments,firstProductAssignments,
      secondProductAssignments,restoreAssignments]) (s : MachineState) :
    ∀ i,ProtectedIndex i → (run args s).indices i=s.indices i := by
  have hw : ∀ a,a ∈ args → destination a < 94000 ∨
      (94600 ≤ destination a ∧ destination a < 94700) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl <;> decide
  intro i hi
  apply run_index_outside
  intro a ha he
  have hd := hw a ha
  unfold ProtectedIndex at hi
  omega

theorem ssa_frame (lower upper : ℕ) (args : List Assignment) (s : MachineState)
    (hArgs : args ∈ [saveAssignments,storageAssignments,conjugateAssignments,rowsAssignments,
      firstProductAssignments,secondProductAssignments,restoreAssignments]) :
    Frame lower upper s (run args s) := by
  have hw : ∀ a,a ∈ args → ¬ StableIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold StableIndex <;> decide
  refine ⟨?_,?_,?_⟩
  · intro a _
    exact congrFun (run_memory args s) a
  · intro i hi
    apply run_index_outside
    intro a ha he
    exact hw a ha (he ▸ hi)
  · intro i _
    exact congrFun (run_reals args s) i

theorem storage_state (n output base : ℕ) (s : MachineState)
    (hn : s.indices 94200=n) (hz : s.indices 94090=0) (ht : s.indices 94092=2)
    (ho : s.indices 91061=output) (hb : s.indices 91062=base) :
    Storage n output base (run storageAssignments s) := by
  rcases storage_values s n hn hz ht with ⟨h1,h2,h3,h4,h5,h6,_⟩
  exact ⟨h1.trans ho,h2.trans hb,by simpa [hb] using h3,by simpa [hb] using h4,
    by simpa [hb] using h5,by simpa [hb] using h6⟩

theorem conjugate_values {n output base : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n output base s) :
    (run conjugateAssignments s).indices 0=n ∧
      (run conjugateAssignments s).indices 16=base ∧
      (run conjugateAssignments s).indices 17=base+2*(n*n) := by
  simp [conjugateAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,k.unitary,k.dual]

theorem rows_values {n output base : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n output base s) :
    (run rowsAssignments s).indices 94620=n ∧
      (run rowsAssignments s).indices 94621=output ∧
      (run rowsAssignments s).indices 94622=base+2*(n*n) := by
  simp [rowsAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,k.transposed,k.dual]

theorem firstProduct_values {n output base : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n output base s) :
    (run firstProductAssignments s).indices 47000=n ∧
      (run firstProductAssignments s).indices 47001=n ∧
      (run firstProductAssignments s).indices 47002=base+2*(n*n) ∧
      (run firstProductAssignments s).indices 47003=initial.indices 34 ∧
      (run firstProductAssignments s).indices 47004=base+4*(n*n) := by
  have h34 := h.metadata 34 (by decide) (by decide)
  simp [firstProductAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,k.dual,k.intermediate,h34]

theorem secondProduct_values {n output base : ℕ} {initial s : MachineState}
    (h : Cache initial s) (hn : initial.indices 0=n) (k : Storage n output base s) :
    (run secondProductAssignments s).indices 47000=n ∧
      (run secondProductAssignments s).indices 47001=n ∧
      (run secondProductAssignments s).indices 47002=base+4*(n*n) ∧
      (run secondProductAssignments s).indices 47003=base ∧
      (run secondProductAssignments s).indices 47004=base+6*(n*n) := by
  simp [secondProductAssignments,run,applyAssignment,destination,value,h.zero,h.count,hn,k.unitary,k.intermediate,k.triangular]

end NLARootSeedTriangularState
end
