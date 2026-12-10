module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableSetup NLABrentKungLaurentTableData

theorem initial_invariant (radix e rows source mbase output B : ℕ) (q : ℕ → Polynomial ℂ)
    (M : Polynomial ℂ) (s : MachineState) (h : Inputs e rows source mbase output B s)
    (hQWords : ∀ r<rows,∀ i<e,readComplex s.memory (rowBase e source r) i=(q r).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    Invariant radix e rows source mbase output B q M s 0
      (prepared radix 0 1 (initialAssignments radix) s) := by
  let ready := prepared radix 0 1 (initialAssignments radix) s
  have hRaw (r : ℕ) (hLo : 3100≤r) (hHi : r≤3105) : ready.indices r=s.indices r := by
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  have hInput : Inputs e rows source mbase output B ready :=
    ⟨(hRaw 3100 (by decide) (by decide)).trans h.degree,
      (hRaw 3101 (by decide) (by decide)).trans h.rowCount,
      (hRaw 3102 (by decide) (by decide)).trans h.sourceBase,
      (hRaw 3103 (by decide) (by decide)).trans h.modulus,
      (hRaw 3104 (by decide) (by decide)).trans h.outputBase,
      (hRaw 3105 (by decide) (by decide)).trans h.workspace⟩
  obtain ⟨hCounter,hOne,hStride,hSource,hOutput,hEnd⟩ := initial_values radix {s with pc := 0}
  have hCache : Cache radix e rows source mbase output B 0 ready := by
    refine ⟨hInput,hCounter,hOne,hStride.trans (congrArg (2*·) h.degree),?_,?_,?_⟩
    · change (run (initialAssignments radix) {s with pc := 0}).indices 3134=rowBase e source 0
      simpa only [rowBase_zero] using hSource.trans h.sourceBase
    · change (run (initialAssignments radix) {s with pc := 0}).indices 3135=rowBase e output 0
      simpa only [rowBase_zero] using hOutput.trans h.outputBase
    · change (run (initialAssignments radix) {s with pc := 0}).indices 3140=_
      rw [hEnd,h.degree,h.workspace]
  refine ⟨hCache,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ready,prepared_memory] using hQWords
  · simpa only [ready,prepared_memory] using hMWords
  · intro r hr
    omega
  · intro x hx hw
    exact congrFun (prepared_memory _ _ _ _ _) x
  · intro r hr
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  · intro r hr
    exact congrFun (prepared_registers _ _ _ _ _) r

end NLABrentKungLaurentTableInitialization
