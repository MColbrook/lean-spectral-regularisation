module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀ i, 66300 ≤ i → i ≤ 66305 → f.indices i=s.indices i) : Cache initial f := by
  constructor
  · exact (hi _ (by decide) (by decide)).trans h.count
  · exact (hi _ (by decide) (by decide)).trans h.source
  · exact (hi _ (by decide) (by decide)).trans h.reverse
  · exact (hi _ (by decide) (by decide)).trans h.upper
  · exact (hi _ (by decide) (by decide)).trans h.zero
  · exact (hi _ (by decide) (by decide)).trans h.one

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} := h.preserved (fun _ _ _ => rfl)

theorem capture_values (s : MachineState) :
    Cache s (run captureAssignments s) ∧
    (run captureAssignments s).indices 0=s.indices 0+1 ∧
    (run captureAssignments s).indices 15=s.indices 15 ∧
    (run captureAssignments s).indices 16=s.indices 16 := by
  constructor
  · constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]
  · simp [captureAssignments,run,applyAssignment,destination,value]

theorem setters_preserve_cache {initial s : MachineState} (h : Cache initial s)
    (args : List Assignment) (hArgs : args ∈ [upperAssignments,restoreAssignments]) :
    Cache initial (run args s) := by
  apply h.preserved
  intro i hi hj
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a ∈ [0,15,16,17] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl | rfl <;> simp [upperAssignments,restoreAssignments,destination]
  intro a ha heq
  have hh := hd a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  omega

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [captureAssignments,upperAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 66400 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a ≤ 66305 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl | rfl | rfl <;>
      simp [captureAssignments,upperAssignments,restoreAssignments,destination]
  intro a ha heq
  have hh := hd a ha
  omega

theorem upper_values {initial s : MachineState} (h : Cache initial s) :
    (run upperAssignments s).indices 0=initial.indices 0 ∧
    (run upperAssignments s).indices 15=initial.indices 16 ∧
    (run upperAssignments s).indices 16=initial.indices 17 := by
  simp [upperAssignments,run,applyAssignment,destination,value,
    h.count,h.reverse,h.upper,h.zero]

theorem restore_values {initial s : MachineState} (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 15=initial.indices 15 ∧
    (run restoreAssignments s).indices 16=initial.indices 16 ∧
    (run restoreAssignments s).indices 17=initial.indices 17 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,
    h.count,h.source,h.reverse,h.upper,h.zero]

end NLARootSeedCoefficientUpperMachine
end
