module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableSetup NLABrentKungLaurentTableData

theorem prepared_cache (radix b next e rows source mbase output B j : ℕ)
    (args : List Assignment) (s : MachineState) (h : Cache radix e rows source mbase output B j s)
    (hDest : ∀ a∈args,destination a<3060) :
    Cache radix e rows source mbase output B j (prepared radix b next args s) := by
  apply h.transfer
  intro r hr
  apply prepared_index
  intro a ha
  have hA := hDest a ha
  omega

theorem advance_cache (radix e rows source mbase output B j : ℕ) (s : MachineState)
    (h : Cache radix e rows source mbase output B j s) :
    Cache radix e rows source mbase output B (j+1) (prepared radix 4 1 advanceAssignments s) := by
  have hKeep (r : ℕ) (hne0 : r≠3130) (hne4 : r≠3134) (hne5 : r≠3135) (hLo : 3100≤r) :
      (prepared radix 4 1 advanceAssignments s).indices r=s.indices r := by
    apply prepared_index
    simp [advanceAssignments,destination]
    omega
  obtain ⟨hJ,hS,hO⟩ := advance_values {s with pc := 0}
  refine ⟨⟨(hKeep 3100 (by decide) (by decide) (by decide) (by decide)).trans h.degree,
    (hKeep 3101 (by decide) (by decide) (by decide) (by decide)).trans h.rowCount,
    (hKeep 3102 (by decide) (by decide) (by decide) (by decide)).trans h.sourceBase,
    (hKeep 3103 (by decide) (by decide) (by decide) (by decide)).trans h.modulus,
    (hKeep 3104 (by decide) (by decide) (by decide) (by decide)).trans h.outputBase,
    (hKeep 3105 (by decide) (by decide) (by decide) (by decide)).trans h.workspace⟩,?_,
    (hKeep 3131 (by decide) (by decide) (by decide) (by decide)).trans h.one,
    (hKeep 3133 (by decide) (by decide) (by decide) (by decide)).trans h.stride,?_,?_,
    (hKeep 3140 (by decide) (by decide) (by decide) (by decide)).trans h.workEnd⟩
  · change (run advanceAssignments {s with pc := 0}).indices 3130=_
    rw [hJ,h.counter,h.one]
  · change (run advanceAssignments {s with pc := 0}).indices 3134=_
    rw [hS,h.currentSource,h.stride,←rowBase_succ]
  · change (run advanceAssignments {s with pc := 0}).indices 3135=_
    rw [hO,h.currentOutput,h.stride,←rowBase_succ]

end NLABrentKungLaurentTableCache
