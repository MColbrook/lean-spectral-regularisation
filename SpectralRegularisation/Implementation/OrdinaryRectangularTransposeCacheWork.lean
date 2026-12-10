module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallsWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeSetup
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeCalls

theorem initial_invariant (rows cols source output : ℕ) (s : MachineState)
    (h : Inputs rows cols source output s) :
    Invariant rows cols source output s 0 (prepared 0 1 initialAssignments s) := by
  let ready := prepared 0 1 initialAssignments s
  have hKeep (r : ℕ) (hLo : 3200≤r) (hHi : r≤3203) : ready.indices r=s.indices r := by
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  have hInput : Inputs rows cols source output ready :=
    ⟨(hKeep 3200 (by decide) (by decide)).trans h.rowCount,
      (hKeep 3201 (by decide) (by decide)).trans h.columnCount,
      (hKeep 3202 (by decide) (by decide)).trans h.sourceBase,
      (hKeep 3203 (by decide) (by decide)).trans h.outputBase⟩
  obtain ⟨hJ,hOne,hTwo,hIS,hOS,hS,hO⟩ := initial_values {s with pc := 0}
  have hCache : Cache rows cols source output 0 ready := by
    refine ⟨hInput,hJ,hOne,hTwo,hIS.trans (congrArg (2*·) h.columnCount),
      hOS.trans (congrArg (2*·) h.rowCount),?_,?_⟩
    · change (run initialAssignments {s with pc := 0}).indices 3235=columnSource source 0
      simpa only [columnSource,mul_zero,add_zero] using hS.trans h.sourceBase
    · change (run initialAssignments {s with pc := 0}).indices 3236=rowOutput rows output 0
      simpa only [rowOutput,mul_zero,add_zero] using hO.trans h.outputBase
  refine ⟨hCache,?_,?_,?_,?_⟩
  · intro c hc
    omega
  · intro x hx
    exact congrFun (prepared_memory _ _ _ _) x
  · intro r hr
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  · intro r hr
    exact congrFun (prepared_registers _ _ _ _) r

theorem advance_cache (rows cols source output j : ℕ) (s : MachineState)
    (h : Cache rows cols source output j s) :
    Cache rows cols source output (j+1) (prepared 4 1 advanceAssignments s) := by
  have hKeep (r : ℕ) (hLo : 3200≤r) (hne0 : r≠3230) (hne5 : r≠3235) (hne6 : r≠3236) :
      (prepared 4 1 advanceAssignments s).indices r=s.indices r := by
    apply prepared_index
    simp [advanceAssignments,destination]
    omega
  obtain ⟨hJ,hS,hO⟩ := advance_values {s with pc := 0}
  refine ⟨⟨(hKeep 3200 (by decide) (by decide) (by decide) (by decide)).trans h.rowCount,
    (hKeep 3201 (by decide) (by decide) (by decide) (by decide)).trans h.columnCount,
    (hKeep 3202 (by decide) (by decide) (by decide) (by decide)).trans h.sourceBase,
    (hKeep 3203 (by decide) (by decide) (by decide) (by decide)).trans h.outputBase⟩,?_,
    (hKeep 3231 (by decide) (by decide) (by decide) (by decide)).trans h.one,
    (hKeep 3232 (by decide) (by decide) (by decide) (by decide)).trans h.two,
    (hKeep 3233 (by decide) (by decide) (by decide) (by decide)).trans h.inputStride,
    (hKeep 3234 (by decide) (by decide) (by decide) (by decide)).trans h.outputStride,?_,?_⟩
  · change (run advanceAssignments {s with pc := 0}).indices 3230=_
    rw [hJ,h.counter,h.one]
  · change (run advanceAssignments {s with pc := 0}).indices 3235=_
    rw [hS,h.currentSource,h.two]
    unfold columnSource
    ring
  · change (run advanceAssignments {s with pc := 0}).indices 3236=_
    rw [hO,h.currentOutput,h.outputStride]
    unfold rowOutput
    ring

end NLAOrdinaryRectangularTransposeCache
