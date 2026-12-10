module

public import SpectralRegularisation.Implementation.RootSeedKrylovSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Layout (s : MachineState) : Prop where
  count : 2 ≤ s.indices 0
  hk : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16
  kw : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17
  wx : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 18
  xy : s.indices 18+2*s.indices 0 ≤ s.indices 19

def cacheIndex (i : ℕ) : Prop := (60000 ≤ i ∧ i ≤ 60005) ∨ (60007 ≤ i ∧ i ≤ 60009)

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 60000=initial.indices 0
  hbase : s.indices 60001=initial.indices 15
  kbase : s.indices 60002=initial.indices 16
  wbase : s.indices 60003=initial.indices 17
  xbase : s.indices 60004=initial.indices 18
  ybase : s.indices 60005=initial.indices 19
  one : s.indices 60007=1
  two : s.indices 60008=2
  zero : s.indices 60009=0

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f := by
  constructor
  · exact (hi 60000 (by left;omega)).trans h.count
  · exact (hi 60001 (by left;omega)).trans h.hbase
  · exact (hi 60002 (by left;omega)).trans h.kbase
  · exact (hi 60003 (by left;omega)).trans h.wbase
  · exact (hi 60004 (by left;omega)).trans h.xbase
  · exact (hi 60005 (by left;omega)).trans h.ybase
  · exact (hi 60007 (by right;omega)).trans h.one
  · exact (hi 60008 (by right;omega)).trans h.two
  · exact (hi 60009 (by right;omega)).trans h.zero

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) := by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_counter (s : MachineState) : (run captureAssignments s).indices 60006=0 := by
  simp [captureAssignments,run,applyAssignment,destination,value]

theorem setters_small (args : List Assignment)
    (hArgs : args ∈ [rowAssignments,productAssignments,downAssignments,advanceAssignments,transposeAssignments,restoreAssignments]) :
    ∀a ∈ args, destination a < 60100 ∧ ¬cacheIndex (destination a) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
  rcases hArgs with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [rowAssignments,productAssignments,downAssignments,advanceAssignments,transposeAssignments,
      restoreAssignments,destination,cacheIndex]

theorem setters_cache {initial s : MachineState} (h : Cache initial s) (args : List Assignment)
    (hArgs : args ∈ [rowAssignments,productAssignments,downAssignments,advanceAssignments,transposeAssignments,restoreAssignments]) :
    Cache initial (run args s) := by
  apply h.preserved
  intro i hi
  apply run_index_outside
  intro a ha heq
  exact (setters_small args hArgs a ha).2 (heq ▸ hi)

theorem setters_high (args : List Assignment)
    (hArgs : args ∈ [rowAssignments,productAssignments,downAssignments,advanceAssignments,transposeAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (hi : 60100 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha heq
  have hsmall:=(setters_small args hArgs a ha).1
  omega

end NLARootSeedKrylovMachine
end
