module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheIndex (i : ℕ) : Prop := (66700 ≤ i ∧ i ≤ 66718) ∨ (66740 ≤ i ∧ i ≤ 66742)

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀ i, cacheIndex i → f.indices i=s.indices i) : Cache initial f := by
  constructor
  · intro i hik
    apply (hi (cacheSlot i) ?_).trans (h.low i hik)
    unfold cacheSlot cacheIndex
    split <;> omega
  · exact (hi 66718 (by norm_num [cacheIndex])).trans h.fbase
  · exact (hi 66740 (by norm_num [cacheIndex])).trans h.zero
  · exact (hi 66741 (by norm_num [cacheIndex])).trans h.one
  · exact (hi 66742 (by norm_num [cacheIndex])).trans h.two

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} := h.preserved (fun _ _ => rfl)

theorem capture_cache (initial : MachineState) : Cache initial (run captureAssignments initial) := by
  constructor
  · intro i hi
    rcases hi with rfl|⟨hlo,hhi⟩
    · simp [cacheSlot,captureAssignments,run,applyAssignment,destination,value]
    · interval_cases i <;>
        simp [cacheSlot,captureAssignments,run,applyAssignment,destination,value]
  · simp [captureAssignments,run,applyAssignment,destination,value]
  · simp [captureAssignments,run,applyAssignment,destination,value]
  · simp [captureAssignments,run,applyAssignment,destination,value]
  · simp [captureAssignments,run,applyAssignment,destination,value]

theorem capacity_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (run capacityAssignments s) := by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀ a ∈ capacityAssignments, destination a ∈
      [66720,66721,66722,66723,66724,66725,66730,66731,66732,66733] := by
    simp [capacityAssignments,destination]
  intro a ha heq
  have ha' := hd a ha
  unfold cacheIndex at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
  omega

theorem capacity_values {initial s : MachineState} (h : Cache initial s) :
    Allocated initial (run capacityAssignments s) := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  have h31 : s.indices 66717=initial.indices 31 := h.low 31 (by right; omega)
  constructor
  · exact capacity_cache h
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h0,h31,h.fbase,h.zero,h.one,h.two,differenceBase,descendingBase,transposeBase,
      rowBase,updatedBase,workspaceEnd] <;> ring

theorem Allocated.preserved {initial s f : MachineState} (h : Allocated initial s)
    (hi : ∀ i, 66700 ≤ i → i ≤ 66742 → f.indices i=s.indices i) : Allocated initial f := by
  constructor
  · apply h.toCache.preserved
    intro i hik
    unfold cacheIndex at hik
    exact hi i (by omega) (by omega)
  · exact (hi 66733 (by decide) (by decide)).trans h.square
  · exact (hi 66730 (by decide) (by decide)).trans h.matrixSpan
  · exact (hi 66731 (by decide) (by decide)).trans h.vectorSpan
  · exact (hi 66732 (by decide) (by decide)).trans h.polynomialSpan
  · exact (hi 66720 (by decide) (by decide)).trans h.difference
  · exact (hi 66721 (by decide) (by decide)).trans h.descending
  · exact (hi 66722 (by decide) (by decide)).trans h.transpose
  · exact (hi 66723 (by decide) (by decide)).trans h.row
  · exact (hi 66724 (by decide) (by decide)).trans h.updated
  · exact (hi 66725 (by decide) (by decide)).trans h.frontier

theorem Allocated.pc_transfer {initial s : MachineState} (h : Allocated initial s) (pc : ℕ) :
    Allocated initial {s with pc:=pc} := h.preserved (fun _ _ _ => rfl)

theorem setters_allocated {initial s : MachineState} (h : Allocated initial s)
    (args : List Assignment) (hArgs : args ∈ [differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments]) :
    Allocated initial (run args s) := by
  apply h.preserved
  intro i hi hj
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a < 60000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments,destination]
  intro a ha heq
  have ha' := hd a ha
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [captureAssignments,capacityAssignments,differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments]) (s : MachineState) (i : ℕ) (hi : 66800 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a ≤ 66742 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [captureAssignments,capacityAssignments,differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments,destination]
  intro a ha heq
  have ha' := hd a ha
  omega

theorem difference_values {initial s : MachineState} (h : Allocated initial s) :
    (run differenceAssignments s).indices 0=2*initial.indices 0 ∧
      (run differenceAssignments s).indices 15=initial.indices 26 ∧
      (run differenceAssignments s).indices 16=initial.indices 91050 ∧
      (run differenceAssignments s).indices 17=differenceBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  have h26 : s.indices 66712=initial.indices 26 := h.low 26 (by right; omega)
  simp [differenceAssignments,run,applyAssignment,destination,value,h0,h26,h.vectorSpan,h.difference,h.fbase,h.zero]

theorem reverse_values {initial s : MachineState} (h : Allocated initial s) :
    (run reverseAssignments s).indices 0=initial.indices 0 ∧
      (run reverseAssignments s).indices 15=differenceBase initial ∧
      (run reverseAssignments s).indices 16=descendingBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  simp [reverseAssignments,run,applyAssignment,destination,value,h0,h.difference,h.descending,h.zero]

theorem transpose_values {initial s : MachineState} (h : Allocated initial s) :
    (run transposeAssignments s).indices 3200=initial.indices 0 ∧
      (run transposeAssignments s).indices 3201=initial.indices 0 ∧
      (run transposeAssignments s).indices 3202=initial.indices 30 ∧
      (run transposeAssignments s).indices 3203=transposeBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  have h30 : s.indices 66716=initial.indices 30 := h.low 30 (by right; omega)
  simp [transposeAssignments,run,applyAssignment,destination,value,h0,h30,h.transpose,h.zero]

theorem product_values {initial s : MachineState} (h : Allocated initial s) :
    (run productAssignments s).indices 47000=initial.indices 0 ∧
      (run productAssignments s).indices 47001=1 ∧
      (run productAssignments s).indices 47002=transposeBase initial ∧
      (run productAssignments s).indices 47003=descendingBase initial ∧
      (run productAssignments s).indices 47004=rowBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  simp [productAssignments,run,applyAssignment,destination,value,h0,h.transpose,h.descending,h.row,h.one,h.zero]

theorem copy_values {initial s : MachineState} (h : Allocated initial s) :
    (run copyAssignments s).indices 0=initial.indices 0*initial.indices 0 ∧
      (run copyAssignments s).indices 15=initial.indices 16 ∧
      (run copyAssignments s).indices 16=updatedBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  have h16 : s.indices 66702=initial.indices 16 := h.low 16 (by right; omega)
  simp [copyAssignments,run,applyAssignment,destination,value,h0,h16,h.square,h.updated,h.zero]

theorem update_values {initial s : MachineState} (h : Allocated initial s) :
    (run updateAssignments s).indices 0=2*initial.indices 0 ∧
      (run updateAssignments s).indices 15=initial.indices 16 ∧
      (run updateAssignments s).indices 16=rowBase initial ∧
      (run updateAssignments s).indices 17=updatedBase initial := by
  have h0 : s.indices 66700=initial.indices 0 := h.low 0 (by left; rfl)
  have h16 : s.indices 66702=initial.indices 16 := h.low 16 (by right; omega)
  simp [updateAssignments,run,applyAssignment,destination,value,h0,h16,h.vectorSpan,h.row,h.updated,h.zero]

end NLARootSeedRowUpdateMachine
end
