module

public import SpectralRegularisation.Implementation.RootSeedTriangularProgramWork

@[expose] public section

/-! Saved original metadata for the fixed physical triangular constructor.
These fields are created by actual natural-register instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedTriangularProgram

def savedIndices : List ℕ := [94090,94091,94092,94200,
  94215,94216,94217,94218,94219,94220,94221,94222,94223,94224,94225,
  94226,94227,94228,94229,94230,94231,94232,94233,94234,94235,94245]

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 94200 = initial.indices 0
  metadata : ∀ i,15 ≤ i → i ≤ 35 → s.indices (94200+i) = initial.indices i
  precision : s.indices 94245 = initial.indices 4500
  zero : s.indices 94090 = 0
  one : s.indices 94091 = 1
  two : s.indices 94092 = 2

theorem Cache.transfer {initial s t : MachineState} (h : Cache initial s)
    (hi : ∀ i,i ∈ savedIndices → t.indices i = s.indices i) : Cache initial t := by
  constructor
  · rw [hi 94200 (by simp [savedIndices])];exact h.count
  · intro i hi' hi''
    rw [hi (94200+i) (by interval_cases i <;> simp [savedIndices])]
    exact h.metadata i hi' hi''
  · rw [hi 94245 (by simp [savedIndices])];exact h.precision
  · rw [hi 94090 (by simp [savedIndices])];exact h.zero
  · rw [hi 94091 (by simp [savedIndices])];exact h.one
  · rw [hi 94092 (by simp [savedIndices])];exact h.two

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (inputPC outputPC : ℕ) :
    Cache {initial with pc:=inputPC} {s with pc:=outputPC} := by
  exact {h with}

theorem Cache.run_transfer {initial s : MachineState} (h : Cache initial s) (args : List Assignment)
    (hWrites : ∀ a,a ∈ args → destination a ∉ savedIndices) : Cache initial (run args s) := by
  apply h.transfer
  intro i hi
  apply run_index_outside
  intro a ha he
  exact hWrites a ha (he ▸ hi)

theorem save_cache (initial : MachineState) : Cache initial (run saveAssignments initial) := by
  constructor
  · simp [saveAssignments,run,applyAssignment,destination,value]
  · intro i hi hj
    interval_cases i <;> simp [saveAssignments,run,applyAssignment,destination,value]
  · simp [saveAssignments,run,applyAssignment,destination,value]
  · simp [saveAssignments,run,applyAssignment,destination,value]
  · simp [saveAssignments,run,applyAssignment,destination,value]
  · simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_low_frame (initial : MachineState) (i : ℕ) (hi : i < 94000) :
    (run saveAssignments initial).indices i = initial.indices i := by
  apply run_index_outside
  intro a ha
  simp [saveAssignments] at ha
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
    ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
    subst a <;> simp only [destination] <;> omega

theorem setters_preserve_cache {initial s : MachineState} (h : Cache initial s) (args : List Assignment)
    (hArgs : args ∈ [storageAssignments,conjugateAssignments,rowsAssignments,
      firstProductAssignments,secondProductAssignments,restoreAssignments]) :
    Cache initial (run args s) := by
  apply h.run_transfer
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
  rcases hArgs with hArgs | hArgs | hArgs | hArgs | hArgs | hArgs <;> subst args <;> decide

theorem storage_values (s : MachineState) (n : ℕ) (hn : s.indices 94200 = n)
    (hz : s.indices 94090 = 0) (ht : s.indices 94092 = 2) :
    (run storageAssignments s).indices 94161 = s.indices 91061 ∧
      (run storageAssignments s).indices 94163 = s.indices 91062 ∧
      (run storageAssignments s).indices 94164 = s.indices 91062+2*(n*n) ∧
      (run storageAssignments s).indices 94167 = s.indices 91062+4*(n*n) ∧
      (run storageAssignments s).indices 94165 = s.indices 91062+6*(n*n) ∧
      (run storageAssignments s).indices 94166 = s.indices 91062+8*(n*n) ∧
      (run storageAssignments s).indices 3200 = n ∧ (run storageAssignments s).indices 3201 = n ∧
      (run storageAssignments s).indices 3202 = s.indices 91061 ∧
      (run storageAssignments s).indices 3203 = s.indices 91062 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [storageAssignments,run,applyAssignment,destination,value,hn,hz,ht] <;> ring

theorem restore_values (initial s : MachineState) (h : Cache initial s) :
    (run restoreAssignments s).indices 0 = initial.indices 0 ∧
      (run restoreAssignments s).indices 4500 = initial.indices 4500 ∧
      (run restoreAssignments s).indices 31 = s.indices 94166 ∧
      (run restoreAssignments s).indices 91063 = s.indices 94163 ∧
      (run restoreAssignments s).indices 91064 = s.indices 94164 ∧
      (run restoreAssignments s).indices 91065 = s.indices 94165 ∧
      (run restoreAssignments s).indices 91066 = s.indices 94166 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,h.zero,h.count,h.precision]

set_option maxHeartbeats 1000000 in
theorem restore_metadata (initial s : MachineState) (h : Cache initial s)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i ≠ 31) :
    (run restoreAssignments s).indices i = initial.indices i := by
  have hm := h.metadata i hi hj
  interval_cases i <;> first | omega |
    simpa [restoreAssignments,run,applyAssignment,destination,value,h.zero] using hm

end NLARootSeedTriangularCache
end
