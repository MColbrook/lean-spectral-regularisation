module

public import SpectralRegularisation.Implementation.RootFFTOverlapPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate

theorem inputData_of_frame (L b source output : ℕ) (s u : MachineState)
    (h : InputData L b source output s)
    (hi : ∀i,65000 ≤ i → i ≤ 65003 → u.indices i=s.indices i) :
    InputData L b source output u := by
  exact ⟨(hi _ (by decide) (by decide)).trans h.lengthWord,
    (hi _ (by decide) (by decide)).trans h.blockWord,
    (hi _ (by decide) (by decide)).trans h.sourceWord,
    (hi _ (by decide) (by decide)).trans h.outputWord,h.positive,h.separation⟩

theorem prepared_keeps_index (s : MachineState) (i : ℕ)
    (h0 : i≠0) (h16 : i≠16) (h17 : i≠17) (h13 : i≠65013) (h14 : i≠65014) :
    (prepared s).indices i=s.indices i := by
  simp [prepared,addressed,selected,Function.update_of_ne h0,Function.update_of_ne h16,
    Function.update_of_ne h17,Function.update_of_ne h13,Function.update_of_ne h14]

theorem prepared_cache {L b source output q : ℕ} {s : MachineState}
    (h : Cache L b source output q s) : Cache L b source output q (prepared s) := by
  constructor
  · apply inputData_of_frame _ _ _ _ s _ h.inputs
    intro i hlo hhi
    exact prepared_keeps_index s i (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (prepared_keeps_index s 65010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.counter
  · exact (prepared_keeps_index s 65011 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limitWord
  · exact (prepared_keeps_index s 65012 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.oneWord
  · exact (prepared_keeps_index s 65015 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sourceStride
  · exact (prepared_keeps_index s 65016 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.outputStride
  · exact (prepared_keeps_index s 65017 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.zeroWord
  · exact h.scalar

theorem cache_of_large_frames {L b source output q : ℕ} {s u : MachineState}
    (h : Cache L b source output q s)
    (hi : ∀i,6 ≤ i → u.indices i=s.indices i)
    (hr : ∀r,7 ≤ r → u.registers r=s.registers r) :
    Cache L b source output q u := by
  constructor
  · apply inputData_of_frame _ _ _ _ s u h.inputs
    intro i hlo hhi
    exact hi i (by omega)
  · exact (hi _ (by decide)).trans h.counter
  · exact (hi _ (by decide)).trans h.limitWord
  · exact (hi _ (by decide)).trans h.oneWord
  · exact (hi _ (by decide)).trans h.sourceStride
  · exact (hi _ (by decide)).trans h.outputStride
  · exact (hi _ (by decide)).trans h.zeroWord
  · have he : inputValue u=inputValue s := Complex.ext (hr 8 (by decide)) (hr 9 (by decide))
    exact he.trans h.scalar

theorem incremented_cache {L b source output q : ℕ} {s : MachineState}
    (h : Cache L b source output q s) :
    Cache L b source output (q+1) (incremented s) := by
  constructor
  · apply inputData_of_frame _ _ _ _ s _ h.inputs
    intro i hlo hhi
    simp [incremented,Function.update_of_ne (by omega : i≠65010)]
  · simp [incremented,h.counter,h.oneWord]
  · simpa [incremented] using h.limitWord
  · simpa [incremented] using h.oneWord
  · simpa [incremented] using h.sourceStride
  · simpa [incremented] using h.outputStride
  · simpa [incremented] using h.zeroWord
  · exact h.scalar

theorem reverseIndex_as_lt_one (L q : ℕ) :
    (if q < 1 then 0 else L-q)=reverseIndex L q := by
  by_cases hz : q=0
  · simp [hz,reverseIndex]
  · simp [reverseIndex,hz,show ¬q < 1 by omega]

theorem prepared_values {L b source output q : ℕ} {s : MachineState}
    (h : Cache L b source output q s) :
    (prepared s).pc=10 ∧ (prepared s).indices 0=2*b ∧
      (prepared s).indices 16=source+reverseIndex L q*(4*b) ∧
      (prepared s).indices 17=output+q*(2*b) ∧
      inputValue (prepared s)=(L:ℂ)⁻¹ := by
  refine ⟨rfl,?_,?_,?_,h.scalar⟩
  · simp [prepared,addressed,selected,h.outputStride,h.zeroWord]
  · by_cases hq : q=0
    · simp [prepared,addressed,selected,h.counter,h.oneWord,h.inputs.lengthWord,
        h.inputs.sourceWord,h.sourceStride,reverseIndex,hq]
    · simp [prepared,addressed,selected,h.counter,h.oneWord,h.inputs.lengthWord,
        h.inputs.sourceWord,h.sourceStride,reverseIndex,hq,show ¬q < 1 by omega]
  · simp [prepared,addressed,selected,h.counter,h.inputs.outputWord,h.outputStride]

theorem prepared_high (s : MachineState) (i : ℕ) (hi : 65100 ≤ i) :
    (prepared s).indices i=s.indices i :=
  prepared_keeps_index s i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem incremented_high (s : MachineState) (i : ℕ) (hi : 65100 ≤ i) :
    (incremented s).indices i=s.indices i := by
  simp [incremented,Function.update_of_ne (by omega : i≠65010)]

end NLARootFFTOverlapDecoder
end
