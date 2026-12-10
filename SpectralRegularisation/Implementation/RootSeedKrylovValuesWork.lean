module

public import SpectralRegularisation.Implementation.RootSeedKrylovCacheWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem row_values {initial s : MachineState} (h : Cache initial s) (j : ℕ) (hj : s.indices 60006=j) :
    (run rowAssignments s).indices 0=initial.indices 0 ∧
    (run rowAssignments s).indices 15=initial.indices 18 ∧
    (run rowAssignments s).indices 16=initial.indices 17+2*(initial.indices 0*j) := by
  simp [rowAssignments,run,applyAssignment,destination,value,h.zero,h.two,h.count,h.xbase,h.wbase,hj]

theorem product_values {initial s : MachineState} (h : Cache initial s) :
    (run productAssignments s).indices 47000=initial.indices 0 ∧
    (run productAssignments s).indices 47001=1 ∧
    (run productAssignments s).indices 47002=initial.indices 15 ∧
    (run productAssignments s).indices 47003=initial.indices 18 ∧
    (run productAssignments s).indices 47004=initial.indices 19 := by
  simp [productAssignments,run,applyAssignment,destination,value,h.zero,h.one,h.count,h.hbase,h.xbase,h.ybase]

theorem down_values {initial s : MachineState} (h : Cache initial s) :
    (run downAssignments s).indices 0=initial.indices 0 ∧
    (run downAssignments s).indices 15=initial.indices 19 ∧
    (run downAssignments s).indices 16=initial.indices 18 := by
  simp [downAssignments,run,applyAssignment,destination,value,h.zero,h.count,h.xbase,h.ybase]

theorem transpose_values {initial s : MachineState} (h : Cache initial s) :
    (run transposeAssignments s).indices 3200=initial.indices 0 ∧
    (run transposeAssignments s).indices 3201=initial.indices 0 ∧
    (run transposeAssignments s).indices 3202=initial.indices 17 ∧
    (run transposeAssignments s).indices 3203=initial.indices 16 := by
  simp [transposeAssignments,run,applyAssignment,destination,value,h.zero,h.count,h.wbase,h.kbase]

theorem restore_values {initial s : MachineState} (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 15=initial.indices 15 ∧
    (run restoreAssignments s).indices 16=initial.indices 16 ∧
    (run restoreAssignments s).indices 17=initial.indices 17 ∧
    (run restoreAssignments s).indices 18=initial.indices 18 ∧
    (run restoreAssignments s).indices 19=initial.indices 19 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,h.zero,h.count,h.hbase,h.kbase,h.wbase,h.xbase,h.ybase]

theorem advance_value {initial s : MachineState} (h : Cache initial s) :
    (run advanceAssignments s).indices 60006=s.indices 60006+1 := by
  simp [advanceAssignments,run,applyAssignment,destination,value,h.one]

end NLARootSeedKrylovMachine
end
