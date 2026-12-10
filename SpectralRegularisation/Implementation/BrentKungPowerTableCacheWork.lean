module

public import SpectralRegularisation.Implementation.BrentKungPowerTableDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungPowerTableProgram NLABrentKungPowerTableSetup NLABrentKungPowerTableData

theorem prepared_inputs (radix b next e steps sbase mbase table B : ℕ)
    (args : List Assignment) (s : MachineState) (h : Inputs e steps sbase mbase table B s)
    (hOut : ∀ r,2600≤r → r≤2605 → ∀ a∈args,r≠destination a) :
    Inputs e steps sbase mbase table B (prepared radix b next args s) := by
  exact ⟨(prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.degree,
    (prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.stepCount,
    (prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.source,
    (prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.modulus,
    (prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.tableBase,
    (prepared_index _ _ _ _ _ _ (hOut _ (by decide) (by decide))).trans h.workspace⟩

theorem prepared_cache (radix b next e steps sbase mbase table B j : ℕ)
    (args : List Assignment) (s : MachineState) (h : Cache radix e steps sbase mbase table B j s)
    (hOut : ∀ r,2560≤r → ∀ a∈args,r≠destination a) :
    Cache radix e steps sbase mbase table B j (prepared radix b next args s) := by
  apply cache_of_high_frame _ _ _ _ _ _ _ _ s _ h
  intro r hr
  exact prepared_index _ _ _ _ _ _ (hOut r hr)

theorem initial_cache (radix e steps sbase mbase table B : ℕ) (s : MachineState)
    (h : Inputs e steps sbase mbase table B s) :
    Cache radix e steps sbase mbase table B 0
      (prepared radix 0 1 (initialAssignments radix) s) := by
  obtain ⟨hOne,hCounter,hStride,hCurrent,hNext,hRows,hWords,hEnd,hCount,hBase⟩ :=
    initial_values radix {s with pc := 0}
  refine ⟨prepared_inputs _ _ _ _ _ _ _ _ _ _ s h ?_,hOne,hCounter,?_,?_,?_,?_,?_⟩
  · intro r hlo hhi
    simp [initialAssignments,destination]
    omega
  · exact hStride.trans (congrArg (2*·) h.degree)
  · exact hCurrent.trans (h.tableBase.trans (rowBase_zero e table).symm)
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2705=rowBase e table (0+1)
    rw [hNext,h.tableBase,h.degree]
    simp [rowBase]
  · exact hRows.trans (congrArg (·+1) h.stepCount)
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2740=_
    rw [hEnd,h.degree,h.workspace]

theorem advance_cache (radix e steps sbase mbase table B j : ℕ) (s : MachineState)
    (h : Cache radix e steps sbase mbase table B j s) :
    Cache radix e steps sbase mbase table B (j+1)
      (prepared radix 7 4 advanceAssignments s) := by
  obtain ⟨hCounter,hCurrent,hNext⟩ := advance_values {s with pc := 0}
  have hKeep (r : ℕ) (hr : r≠7 ∧ r≠2701 ∧ r≠2704 ∧ r≠2705) :
      (prepared radix 7 4 advanceAssignments s).indices r=s.indices r := by
    apply prepared_index
    simpa [advanceAssignments,destination] using hr
  refine ⟨prepared_inputs _ _ _ _ _ _ _ _ _ _ s h.toInputs ?_,
    (hKeep 2700 (by decide)).trans h.one,?_,(hKeep 2703 (by decide)).trans h.stride,
    hCurrent.trans h.next,?_,(hKeep 2706 (by decide)).trans h.rows,
    (hKeep 2740 (by decide)).trans h.workEnd⟩
  · intro r hlo hhi
    simp [advanceAssignments,destination]
    omega
  · change (run advanceAssignments {s with pc := 0}).indices 2701=j+1
    rw [hCounter,h.counter,h.one]
  · change (run advanceAssignments {s with pc := 0}).indices 2705=rowBase e table (j+1+1)
    rw [hNext,h.next,h.stride]
    exact (rowBase_succ e table (j+1)).symm

end NLABrentKungPowerTableCache
