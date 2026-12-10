module

/- Polynomial refinement of the actual shifted ordinary-array AXPY kernel.
Support promises use degree<count, including an empty zero-polynomial input. -/
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork
public import SpectralRegularisation.Implementation.ToomCoefficientSemanticsWork

@[expose] public section

noncomputable section

namespace NLAToomShiftedAccumulate

open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAToomCoefficientSemantics Polynomial

theorem complexWord_shift (memory : ℕ → ℝ) (base shift i : ℕ) :
    complexWord memory (base + 2 * shift) i = complexWord memory base (shift + i) := by
  apply Complex.ext <;> dsimp [complexWord] <;> congr 1 <;> ring

theorem coefficient_zero_after_count (q : Polynomial ℂ) (count t : ℕ)
    (hDegree : q.degree < count) (ht : count ≤ t) : q.coeff t = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact hDegree.trans_le (by exact_mod_cast ht)

/-- The existing actual 27-entry kernel performs one exact shifted polynomial
addition. All buffer words are ordinary memory data; no trace witness or
updated-output certificate is supplied. -/
theorem shifted_accumulate_correct (p q : Polynomial ℂ) (α : ℂ)
    (outputCount inputCount shift source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = inputCount)
    (hSource : s.indices 16 = source) (hDestination : s.indices 17 = destination + 2 * shift)
    (hScalar : inputValue s = α) (hFits : shift + inputCount ≤ outputCount)
    (hDegree : q.degree < inputCount)
    (hInput : ∀ i < inputCount, complexWord s.memory source i = q.coeff i)
    (hOutput : ∀ i < outputCount, complexWord s.memory destination i = p.coeff i)
    (hSeparate : destination + 2 * outputCount ≤ source ∨ source + 2 * inputCount ≤ destination) :
    ∃ steps final, execute accumulateProgram steps s = some final ∧ Halted accumulateProgram final ∧
      final.pc = 26 ∧
      (∀ t < outputCount, complexWord final.memory destination t =
        (p + α • (X ^ shift * q)).coeff t) ∧
      (∀ address, address < destination + 2 * shift ∨
        destination + 2 * shift + 2 * inputCount ≤ address → final.memory address = s.memory address) ∧
      final.indices 0 = inputCount ∧ (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 22 * inputCount + 5 := by
  obtain ⟨steps, final, he, hh, hp, hw, hf, hn, hi, hr, ht⟩ :=
    accumulateProgram_correct inputCount source (destination + 2 * shift) α s hpc hCount
      hSource hDestination hScalar (by rcases hSeparate with h | h <;> omega)
  have hOutsideWord (t : ℕ) (hT : t < shift ∨ shift + inputCount ≤ t) :
      complexWord final.memory destination t = complexWord s.memory destination t := by
    have hRe := hf (destination + 2 * t) (by omega)
    have hIm := hf (destination + 2 * t + 1) (by omega)
    apply Complex.ext <;> dsimp [complexWord] <;> assumption
  refine ⟨steps, final, he, hh, hp, ?_, hf, hn, hi, hr, ht⟩
  intro t hT
  rw [Polynomial.coeff_add, weighted_shift_coeff]
  by_cases hBefore : t < shift
  · rw [hOutsideWord t (Or.inl hBefore), hOutput t hT,
      if_neg (by omega : ¬ shift ≤ t), add_zero]
  · have hShift : shift ≤ t := by omega
    rw [if_pos hShift]
    by_cases hWithin : t < shift + inputCount
    · have hSmall : t - shift < inputCount := by omega
      have hFit : shift + (t - shift) = t := by omega
      have hWord := hw (t - shift) hSmall
      rw [complexWord_shift, complexWord_shift, hFit, hOutput t hT, hInput _ hSmall] at hWord
      exact hWord
    · rw [hOutsideWord t (Or.inr (by omega)), hOutput t hT,
        coefficient_zero_after_count q inputCount (t - shift) hDegree (by omega), mul_zero, add_zero]

theorem shifted_accumulate_in_caller (before after : Program) (stop : Instruction)
    (p q : Polynomial ℂ) (α : ℂ) (outputCount inputCount shift source destination : ℕ)
    (s : MachineState) (hpc : s.pc = before.length) (hCount : s.indices 0 = inputCount)
    (hSource : s.indices 16 = source) (hDestination : s.indices 17 = destination + 2 * shift)
    (hScalar : inputValue s = α) (hFits : shift + inputCount ≤ outputCount)
    (hDegree : q.degree < inputCount)
    (hInput : ∀ i < inputCount, complexWord s.memory source i = q.coeff i)
    (hOutput : ∀ i < outputCount, complexWord s.memory destination i = p.coeff i)
    (hSeparate : destination + 2 * outputCount ≤ source ∨ source + 2 * inputCount ≤ destination) :
    ∃ steps final, execute (embedProgram before accumulateProgram after stop) steps s = some final ∧
      (embedProgram before accumulateProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 26 ∧
      (∀ t < outputCount, complexWord final.memory destination t = (p + α • (X ^ shift * q)).coeff t) ∧
      (∀ address, address < destination + 2 * shift ∨
        destination + 2 * shift + 2 * inputCount ≤ address → final.memory address = s.memory address) ∧
      final.indices 0 = inputCount ∧ (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 22 * inputCount + 5 := by
  let sourceState : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hw, hf, hn, hi, hr, ht⟩ :=
    shifted_accumulate_correct p q α outputCount inputCount shift source destination sourceState
      rfl hCount hSource hDestination hScalar hFits hDegree hInput hOutput hSeparate
  have hStart : relocateState before.length sourceState = s := by
    cases s
    simp_all only [sourceState, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hw, hf, hn, hi, hr, ht⟩
  · have h := embedProgram_execute before accumulateProgram after stop steps sourceState final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before accumulateProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomShiftedAccumulate
