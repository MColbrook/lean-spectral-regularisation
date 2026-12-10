module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheIndex (i : ℕ) : Prop := (66500 ≤ i ∧ i ≤ 66512) ∨ (66540 ≤ i ∧ i ≤ 66543)

theorem Cache.preserved {q R : ℕ} {initial s f : MachineState} (h : Cache q R initial s)
    (hi : ∀ i, cacheIndex i → f.indices i=s.indices i) : Cache q R initial f := by
  constructor
  · exact (hi 66500 (by norm_num [cacheIndex])).trans h.count
  · exact (hi 66501 (by norm_num [cacheIndex])).trans h.abase
  · exact (hi 66502 (by norm_num [cacheIndex])).trans h.hbase
  · exact (hi 66503 (by norm_num [cacheIndex])).trans h.ubase
  · exact (hi 66504 (by norm_num [cacheIndex])).trans h.vbase
  · exact (hi 66505 (by norm_num [cacheIndex])).trans h.kbase
  · exact (hi 66506 (by norm_num [cacheIndex])).trans h.qbase
  · exact (hi 66507 (by norm_num [cacheIndex])).trans h.xbase
  · exact (hi 66508 (by norm_num [cacheIndex])).trans h.ybase
  · exact (hi 66509 (by norm_num [cacheIndex])).trans h.bbase
  · exact (hi 66510 (by norm_num [cacheIndex])).trans h.cbase
  · exact (hi 66511 (by norm_num [cacheIndex])).trans h.ebase
  · exact (hi 66512 (by norm_num [cacheIndex])).trans h.pbase
  · exact (hi 66540 (by norm_num [cacheIndex])).trans h.zero
  · exact (hi 66541 (by norm_num [cacheIndex])).trans h.one
  · exact (hi 66542 (by norm_num [cacheIndex])).trans h.two
  · exact (hi 66543 (by norm_num [cacheIndex])).trans h.coefficient

theorem Cache.pc_transfer {q R : ℕ} {initial s : MachineState} (h : Cache q R initial s) (pc : ℕ) :
    Cache q R initial {s with pc:=pc} := h.preserved (fun _ _ => rfl)

theorem capture_cache (q R : ℕ) (initial : MachineState) :
    Cache q R initial (run (captureAssignments q R) initial) := by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capacity_cache {q R : ℕ} {initial s : MachineState} (h : Cache q R initial s) :
    Cache q R initial (run capacityAssignments s) := by
  apply h.preserved
  intro i hi
  apply run_index_outside
  have hd : ∀ a ∈ capacityAssignments, destination a ∈
      [66513,66514,66515,66516,66517,66530,66531,66532,66533,66534] := by
    simp [capacityAssignments,destination]
  intro a ha heq
  have hh := hd a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  unfold cacheIndex at hi
  omega

theorem capacity_values {q R : ℕ} {initial s : MachineState} (h : Cache q R initial s) :
    Allocated q R initial (run capacityAssignments s) := by
  constructor
  · exact capacity_cache h
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h.count,h.qbase,h.cbase,h.zero,h.one,h.two,h.coefficient,
      reverseBase,upperBase,productBase,inverseBase,workspaceEnd,polynomialFrontier] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h.count,h.qbase,h.cbase,h.zero,h.one,h.two,h.coefficient,
      reverseBase,upperBase,productBase,inverseBase,workspaceEnd,polynomialFrontier] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h.count,h.qbase,h.cbase,h.zero,h.one,h.two,h.coefficient,
      reverseBase,upperBase,productBase,inverseBase,workspaceEnd,polynomialFrontier] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h.count,h.qbase,h.cbase,h.zero,h.one,h.two,h.coefficient,
      reverseBase,upperBase,productBase,inverseBase,workspaceEnd,polynomialFrontier] <;> ring
  · simp [capacityAssignments,run,applyAssignment,destination,value,
      h.count,h.qbase,h.cbase,h.zero,h.one,h.two,h.coefficient,
      reverseBase,upperBase,productBase,inverseBase,workspaceEnd,polynomialFrontier] <;> ring

theorem Allocated.preserved {q R : ℕ} {initial s f : MachineState}
    (h : Allocated q R initial s)
    (hi : ∀ i, 66500 ≤ i → i ≤ 66543 → f.indices i=s.indices i) : Allocated q R initial f := by
  constructor
  · apply h.toCache.preserved
    intro i hik
    unfold cacheIndex at hik
    exact hi i (by omega) (by omega)
  · exact (hi 66513 (by decide) (by norm_num [cacheIndex])).trans h.reverse
  · exact (hi 66514 (by decide) (by norm_num [cacheIndex])).trans h.upper
  · exact (hi 66515 (by decide) (by norm_num [cacheIndex])).trans h.product
  · exact (hi 66516 (by decide) (by norm_num [cacheIndex])).trans h.inverse
  · exact (hi 66517 (by decide) (by norm_num [cacheIndex])).trans h.frontier

theorem Allocated.pc_transfer {q R : ℕ} {initial s : MachineState}
    (h : Allocated q R initial s) (pc : ℕ) : Allocated q R initial {s with pc:=pc} :=
  h.preserved (fun _ _ _ => rfl)

theorem setters_allocated {q R : ℕ} {initial s : MachineState}
    (h : Allocated q R initial s) (args : List Assignment)
    (hArgs : args ∈ [upperAssignments,productAssignments,inverseAssignments,restoreAssignments]) :
    Allocated q R initial (run args s) := by
  apply h.preserved
  intro i hi hj
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a ≤ 47004 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl | rfl | rfl | rfl <;>
      simp [upperAssignments,productAssignments,inverseAssignments,restoreAssignments,destination]
  intro a ha heq
  have hh := hd a ha
  omega

theorem setters_high (q R : ℕ) (args : List Assignment)
    (hArgs : args ∈ [captureAssignments q R,capacityAssignments,upperAssignments,
      productAssignments,inverseAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 66600 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a ∈ args, destination a ≤ 66543 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [captureAssignments,capacityAssignments,upperAssignments,productAssignments,
        inverseAssignments,restoreAssignments,destination]
  intro a ha heq
  have hh := hd a ha
  omega

theorem upper_values {q R : ℕ} {initial s : MachineState} (h : Allocated q R initial s) :
    (run upperAssignments s).indices 0=initial.indices 0 ∧
    (run upperAssignments s).indices 15=initial.indices 26 ∧
    (run upperAssignments s).indices 16=reverseBase q R initial ∧
    (run upperAssignments s).indices 17=upperBase q R initial := by
  simp [upperAssignments,run,applyAssignment,destination,value,
    h.count,h.pbase,h.reverse,h.upper,h.zero]

theorem product_values {q R : ℕ} {initial s : MachineState} (h : Allocated q R initial s) :
    (run productAssignments s).indices 47000=initial.indices 0 ∧
    (run productAssignments s).indices 47001=initial.indices 0 ∧
    (run productAssignments s).indices 47002=initial.indices 19 ∧
    (run productAssignments s).indices 47003=upperBase q R initial ∧
    (run productAssignments s).indices 47004=productBase q R initial := by
  simp [productAssignments,run,applyAssignment,destination,value,
    h.count,h.kbase,h.upper,h.product,h.zero]

theorem inverse_values {q R : ℕ} {initial s : MachineState} (h : Allocated q R initial s) :
    (run inverseAssignments s).indices 1300=initial.indices 0 ∧
    (run inverseAssignments s).indices 1301=productBase q R initial ∧
    (run inverseAssignments s).indices 1302=inverseBase q R initial := by
  simp [inverseAssignments,run,applyAssignment,destination,value,
    h.count,h.product,h.inverse,h.zero]

end NLARootSeedCoefficientMatrixMachine
end
