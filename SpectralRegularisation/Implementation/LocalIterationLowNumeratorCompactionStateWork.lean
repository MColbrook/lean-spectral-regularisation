module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionSetupWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionSpansWork

@[expose] public section

/-! Harmless PC changes, actual scan increment and source-flag fidelity
for the physical compaction invariant. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionState
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCompactionData NLALocalIterationLowNumeratorCompactionSetup
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorInitializationData

theorem cache_pc {original s : MachineState} {j q : ℕ} (h : Cache original j q s) (pc : ℕ) :
    Cache original j q {s with pc:=pc} := by exact {h with toCore:=h.toCore.output_pc pc}

theorem prefix_pc {original input s : MachineState} {j q : ℕ} (h : Prefix original input j q s) (pc : ℕ) :
    Prefix original input j q {s with pc:=pc} :=
  ⟨cache_pc h.cache pc,h.processed_le,h.active_le,h.copied,h.source,h.memory,h.indices,h.registers⟩

theorem core_protected_ne_scan (i : ℕ) (hi : NLALocalIterationLowNumeratorCore.Protected i) : i≠119140 := by
  unfold NLALocalIterationLowNumeratorCore.Protected SavedIndex LayoutIndex at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem cache_bump {original s : MachineState} {j q : ℕ} (h : Cache original j q s) (pc : ℕ) :
    Cache original (j+1) q (countedLoopBump s 119140 119094 pc) := by
  have hc : Core original (original.indices 1) q (countedLoopBump s 119140 119094 pc):=
    h.toCore.transfer (fun i hi=>by simp [countedLoopBump,core_protected_ne_scan i hi])
  exact ⟨hc,by simp [countedLoopBump,h.scan,h.one]⟩

theorem bump_outside (s : MachineState) (pc i : ℕ) (hi : Outside i) :
    (countedLoopBump s 119140 119094 pc).indices i=s.indices i := by
  have hne : i≠119140:=by unfold Outside at hi;omega
  simp [countedLoopBump,hne]

theorem setup_prefix {original input s : MachineState} {j q : ℕ} (h : Prefix original input j q s) :
    Prefix original input j q (setupReady original j s) := by
  refine ⟨setup_cache h.cache,h.processed_le,h.active_le,h.copied,h.source,h.memory,?_,?_⟩
  · intro i hi
    have hn : i≠119147:=by unfold Outside at hi;omega
    have he : (setupReady original j s).indices i=s.indices i:=by simp [setupReady,hn]
    exact he.trans (h.indices i hi)
  · intro i hi
    have hn0 : i≠64:=by omega
    have hn1 : i≠82:=by omega
    simpa only [setupReady,Function.update_of_ne hn1,Function.update_of_ne hn0] using h.registers i hi

theorem setup_flag {original input s : MachineState} {j q : ℕ} (h : Prefix original input j q s)
    (hj : j < original.indices 1) :
    (setupReady original j s).registers 64=sourceFlag original input ⟨j,hj⟩ := by
  rw [(setup_values original j s).1]
  exact h.source _ (NLALocalIterationLowNumeratorCompactionSpans.source_flag_before_compact _ _ _ j hj)

end NLALocalIterationLowNumeratorCompactionState
end
