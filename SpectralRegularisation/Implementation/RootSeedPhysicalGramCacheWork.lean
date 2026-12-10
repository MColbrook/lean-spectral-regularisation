module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramOuterLoopWork

@[expose] public section

/-! Saved ordinary matrix metadata and exact restoration after physical GS. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPhysicalGramProgram NLARootSeedPhysicalGramState
  NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramOuterData

theorem save_extra_values (s : MachineState) :
    (run saveAssignments s).indices 92100 = s.indices 0 ∧
      (run saveAssignments s).indices 92145 = s.indices 4500 := by
  simp [saveAssignments,run,applyAssignment,destination,value]

theorem cache_stable (i : ℕ) (hi : 92100 ≤ i) (hj : i ≤ 92145) : StableIndex i := by
  unfold StableIndex
  omega

theorem restored_metadata (initial s : MachineState)
    (hFrame : ∀ i,StableIndex i → s.indices i = (run saveAssignments initial).indices i)
    (hz : s.indices 92090 = 0) :
    (run restoreAssignments s).indices 0 = initial.indices 0 ∧
      (run restoreAssignments s).indices 4500 = initial.indices 4500 ∧
      (∀ i,15 ≤ i → i ≤ 31 → (run restoreAssignments s).indices i = initial.indices i) := by
  rcases restore_values s hz with ⟨h0,h4500,h61,h62⟩
  refine ⟨?_,?_,?_⟩
  · rw [h0,hFrame 92100 (cache_stable _ (by decide) (by decide))]
    exact (save_extra_values initial).1
  · rw [h4500,hFrame 92145 (cache_stable _ (by decide) (by decide))]
    exact (save_extra_values initial).2
  · intro i hi hj
    rw [restore_metadata s hz i hi hj,hFrame (92100+i) (cache_stable _ (by omega) (by omega))]
    exact save_metadata initial i hi hj

theorem restored_high_frame (initial s : MachineState)
    (hFrame : ∀ i,StableIndex i → s.indices i = (run saveAssignments initial).indices i)
    (i : ℕ) (hi : 90000 ≤ i) (hout : i < 92000 ∨ 93000 ≤ i)
    (h61 : i ≠ 91061) (h62 : i ≠ 91062) :
    (run restoreAssignments s).indices i = initial.indices i := by
  rw [restore_high_frame s i hi h61 h62,hFrame i (by unfold StableIndex;omega)]
  exact save_high_frame initial i hout

end NLARootSeedPhysicalGramCache
end
