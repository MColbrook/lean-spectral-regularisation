module

public import SpectralRegularisation.Implementation.BrentKungModularPowerDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungModularPowerProgram NLABrentKungModularPowerSetup NLABrentKungModularPowerData

theorem prepared_inputs (radix b next e exponent pbase mbase B : ℕ)
 (args : List Assignment) (s : MachineState) (h : Inputs e exponent pbase mbase B s)
 (hOut : ∀ r,22000≤r → r≤22004 → ∀ a∈args,r≠destination a) :
 Inputs e exponent pbase mbase B (prepared radix b next args s) := by
 apply inputs_of_frame _ _ _ _ _ s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

theorem prepared_cache (radix b next e exponent pbase mbase B n : ℕ)
 (args : List Assignment) (s : MachineState)
 (h : Cache radix e exponent pbase mbase B n s)
 (hOut : ∀ r,22000≤r → r≤22018 → ∀ a∈args,r≠destination a) :
 Cache radix e exponent pbase mbase B n (prepared radix b next args s) := by
 apply cache_of_frame _ _ _ _ _ _ _ s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

theorem initial_cache (radix e exponent pbase mbase B : ℕ) (s : MachineState)
 (h : Inputs e exponent pbase mbase B s) :
 Cache radix e exponent pbase mbase B exponent
   (prepared radix 0 1 (initialAssignments radix) s) := by
 obtain ⟨hZero,hOne,hWords,hAcc,hBase,hTemp,hWork,hN,hEnd,hCount,hSrc,hDst⟩ :=
   initial_values radix {s with pc := 0}
 refine ⟨prepared_inputs _ _ _ _ _ _ _ _ _ s h ?_,hOne,?_,?_,?_,?_,?_,?_,?_⟩
 · intro r hlo hhi
   simp [initialAssignments,destination]
   omega
 · exact hWords.trans (congrArg (2*·) h.degree)
 · exact hAcc.trans h.arena
 · change (run (initialAssignments radix) {s with pc := 0}).indices 22014=B+2*e
   rw [hBase,h.arena,h.degree]
 · change (run (initialAssignments radix) {s with pc := 0}).indices 22015=B+4*e
   rw [hTemp,h.arena,h.degree]
 · change (run (initialAssignments radix) {s with pc := 0}).indices 22016=workBase e B
   rw [hWork,h.arena,h.degree]
   rfl
 · exact hN.trans h.exponentValue
 · change (run (initialAssignments radix) {s with pc := 0}).indices 22018=workspaceEnd radix e B
   rw [hEnd,h.arena,h.degree]
   rfl

theorem advance_cache (radix e exponent pbase mbase B n half : ℕ)
 (s : MachineState) (h : Cache radix e exponent pbase mbase B n s)
 (hHalf : s.indices 22019=half) :
 Cache radix e exponent pbase mbase B half
   (prepared radix 18 6 advanceAssignments s) := by
 have hKeep (r : ℕ) (hr : r≠7 ∧ r≠22017) :
   (prepared radix 18 6 advanceAssignments s).indices r=s.indices r := by
   apply prepared_index
   simpa [advanceAssignments,destination] using hr
 refine ⟨prepared_inputs _ _ _ _ _ _ _ _ _ s h.toInputs ?_,
   (hKeep 22010 (by decide)).trans h.one,
   (hKeep 22012 (by decide)).trans h.words,
   (hKeep 22013 (by decide)).trans h.accumulator,
   (hKeep 22014 (by decide)).trans h.base,
   (hKeep 22015 (by decide)).trans h.temporary,
   (hKeep 22016 (by decide)).trans h.work,?_,
   (hKeep 22018 (by decide)).trans h.workEnd⟩
 · intro r hlo hhi
   simp [advanceAssignments,destination]
   omega
 · exact (advance_values {s with pc := 0}).trans hHalf

end NLABrentKungModularPowerCache
