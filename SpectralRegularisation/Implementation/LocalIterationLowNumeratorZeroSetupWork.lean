module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorLayoutValuesWork

@[expose] public section

/-! Actual zero-initialization arguments and their exact immutable-cache
frames. All zero arena words will be produced by MemoryZero, not assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorZeroSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData

theorem zero_safe : NLANaturalIndexSSA.Safe zeroAssignments := by decide

theorem zero_equations (s : MachineState) : ∀ a∈zeroAssignments,
    (run zeroAssignments s).indices (destination a)=value a (run zeroAssignments s).indices :=
  NLANaturalIndexSSA.run_equations zeroAssignments zero_safe s

theorem zero_high (s : MachineState) (i : ℕ) (hi : 59700 <= i) :
    (run zeroAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [zeroAssignments,destination]
  omega

theorem savedIndex_high (i : ℕ) (hi : SavedIndex i) : 59700 <= i := by
  unfold SavedIndex at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem layoutIndex_high (i : ℕ) (hi : LayoutIndex i) : 59700 <= i := by
  unfold LayoutIndex at hi
  omega

theorem zero_saved {initial s : MachineState} (h : Saved initial s) :
    Saved initial (run zeroAssignments s) :=
  NLALocalIterationLowNumeratorSave.Saved.transfer h (fun i hi=>zero_high s i (savedIndex_high i hi))

theorem zero_layout {d r F : ℕ} {s : MachineState} (h : Layout d r F s) :
    Layout d r F (run zeroAssignments s) :=
  NLALocalIterationLowNumeratorLayoutMetadata.Layout.transfer h
    (fun i hi=>zero_high s i (layoutIndex_high i hi))

theorem zero_counters {s : MachineState} {j q : ℕ} (h : Counters j q s) :
    Counters j q (run zeroAssignments s) :=
  NLALocalIterationLowNumeratorSave.Counters.transfer h
    (fun i hi=>zero_high s i (by rcases hi with rfl|rfl <;> decide))

theorem zero_values {initial s : MachineState} (hs : Saved initial s)
    (hl : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) s) :
    (run zeroAssignments s).indices 0=arenaWords (initial.indices 0) (initial.indices 1) ∧
    (run zeroAssignments s).indices 16=initial.indices 31 ∧
    (run zeroAssignments s).indices 31=initial.indices 31+arenaWords (initial.indices 0) (initial.indices 1) := by
  let ready:=run zeroAssignments s
  have hZ : ready.indices 119093=0:=(zero_high s _ (by decide)).trans hs.zero
  have hN : ready.indices 119102=arenaWords (initial.indices 0) (initial.indices 1) :=
    (zero_high s _ (by decide)).trans hl.arena_count
  have hF : ready.indices 119031=initial.indices 31:=(zero_high s _ (by decide)).trans hs.old_frontier
  have hE : ready.indices 119039=initial.indices 31+arenaWords (initial.indices 0) (initial.indices 1) :=
    (zero_high s _ (by decide)).trans hl.frontier
  refine ⟨?_,?_,?_⟩
  · have e:=zero_equations s (.add 0 119102 119093) (by simp [zeroAssignments])
    change ready.indices 0=ready.indices 119102+ready.indices 119093 at e
    simpa only [hN,hZ,Nat.add_zero] using e
  · have e:=zero_equations s (.add 16 119031 119093) (by simp [zeroAssignments])
    change ready.indices 16=ready.indices 119031+ready.indices 119093 at e
    simpa only [hF,hZ,Nat.add_zero] using e
  · have e:=zero_equations s (.add 31 119039 119093) (by simp [zeroAssignments])
    change ready.indices 31=ready.indices 119039+ready.indices 119093 at e
    simpa only [hE,hZ,Nat.add_zero] using e

end NLALocalIterationLowNumeratorZeroSetup
end
