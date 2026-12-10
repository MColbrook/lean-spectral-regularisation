module

public import SpectralRegularisation.Implementation.RootQuotientFFTFusedEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation NLARootQuotientFFTSignedRotation

structure Valid (D shift A B C E : ℕ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  inputs : InputData D shift A B C E s
  pc_eq : s.pc=4
  counter : s.indices 62006=j
  one : s.indices 62007=1
  two : s.indices 62008=2
  zero : s.registers 9=0
  upper : j ≤ D
  plus : ∀k,k < j → complexAt s.memory C k=
    complexAt initial.memory A k+rotate D shift (complexAt initial.memory B) k
  minus : ∀k,k < j → complexAt s.memory E k=
    complexAt initial.memory A k-rotate D shift (complexAt initial.memory B) k
  memoryFrame : ∀x,(x < C ∨ C+2*D ≤ x) → (x < E ∨ E+2*D ≤ x) →
    s.memory x=initial.memory x
  indexFrame : ∀r,r < 62006 ∨ 62015 ≤ r → s.indices r=initial.indices r
  realFrame : ∀r,10 ≤ r → s.registers r=initial.registers r

theorem initialized_valid (D shift A B C E : ℕ) (initial : MachineState)
    (hi : InputData D shift A B C E initial) :
    Valid D shift A B C E initial 0 (initialized initial) := by
  constructor
  · apply inputData_of_frame _ _ _ _ _ _ initial _ hi
    intro r hr
    simp [initialized,
      Function.update_of_ne (by omega : r≠62006),
      Function.update_of_ne (by omega : r≠62007),
      Function.update_of_ne (by omega : r≠62008)]
  · rfl
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · omega
  · intro k hk
    omega
  · intro k hk
    omega
  · intro x hx hy
    rfl
  · intro r hr
    simp [initialized,
      Function.update_of_ne (by omega : r≠62006),
      Function.update_of_ne (by omega : r≠62007),
      Function.update_of_ne (by omega : r≠62008)]
  · intro r hr
    simp [initialized,Function.update_of_ne (by omega : r≠9)]

theorem valid_source (D shift A B C E : ℕ) (initial s : MachineState)
    (j : ℕ) (h : Valid D shift A B C E initial j s)
    (base : ℕ) (hb : base=A ∨ base=B) (k : ℕ) (hk : k < D) :
    complexAt s.memory base k=complexAt initial.memory base k := by
  have hac : disjointSpan D base C := by
    rcases hb with rfl|rfl
    · exact h.inputs.ac
    · exact h.inputs.bc
  have hae : disjointSpan D base E := by
    rcases hb with rfl|rfl
    · exact h.inputs.ae
    · exact h.inputs.be
  apply Complex.ext
  · simpa [complexAt] using h.memoryFrame (base+2*k+0)
      (span_point_outside D base C k 0 hac hk (by decide))
      (span_point_outside D base E k 0 hae hk (by decide))
  · simpa [complexAt] using h.memoryFrame (base+2*k+1)
      (span_point_outside D base C k 1 hac hk (by decide))
      (span_point_outside D base E k 1 hae hk (by decide))

theorem valid_rotation (D shift A B C E : ℕ) (initial s : MachineState)
    (j : ℕ) (h : Valid D shift A B C E initial j s) (hj : j < D) :
    rotate D shift (complexAt s.memory B) j=
      rotate D shift (complexAt initial.memory B) j := by
  unfold rotate
  split
  · exact valid_source _ _ _ _ _ _ initial s j h B (Or.inr rfl) _ (by omega)
  · congr 1
    exact valid_source _ _ _ _ _ _ initial s j h B (Or.inr rfl) _ (by
      have hs:=h.inputs.shiftBound
      omega)

theorem body_valid (D shift A B C E : ℕ) (initial s : MachineState)
    (j : ℕ) (h : Valid D shift A B C E initial j s) (hj : j < D) :
    Valid D shift A B C E initial (j+1) (bodyResult s) := by
  have hm:=body_memory_formula D shift A B C E j s h.inputs h.counter h.one h.two h.zero
  have hu:=valid_source _ _ _ _ _ _ initial s j h A (Or.inl rfl) j hj
  have hv:=valid_rotation _ _ _ _ _ _ initial s j h hj
  constructor
  · apply inputData_of_frame _ _ _ _ _ _ s _ h.inputs
    intro r hr
    exact body_indices_frame s r (Or.inl hr)
  · rfl
  · rw [body_counter,h.counter,h.one]
  · exact (body_one s).trans h.one
  · exact (body_two s).trans h.two
  · exact (body_registers_frame s 9 (by decide)).trans h.zero
  · omega
  · intro k hk
    by_cases he : k=j
    · subst k
      rw [hm,writeOutputs_plus _ D C E j _ _ hj h.inputs.ce,hu,hv]
    · have hkj : k < j := by omega
      rw [hm,(writeOutputs_previous _ D C E j k _ _ hkj hj h.inputs.ce).1]
      exact h.plus k hkj
  · intro k hk
    by_cases he : k=j
    · subst k
      rw [hm,writeOutputs_minus _ D C E j _ _ hj h.inputs.ce,hu,hv]
    · have hkj : k < j := by omega
      rw [hm,(writeOutputs_previous _ D C E j k _ _ hkj hj h.inputs.ce).2]
      exact h.minus k hkj
  · intro x hx hy
    rw [hm,writeOutputs_outside _ D C E j _ _ hj x hx hy]
    exact h.memoryFrame x hx hy
  · intro r hr
    exact (body_indices_frame s r hr).trans (h.indexFrame r hr)
  · intro r hr
    exact (body_registers_frame s r (by omega)).trans (h.realFrame r hr)

theorem finish_result (D shift A B C E : ℕ) (initial s : MachineState)
    (h : Valid D shift A B C E initial D s) :
    Result D shift A B C E initial {s with pc:=38} := by
  constructor
  · apply inputData_of_frame _ _ _ _ _ _ s _ h.inputs
    intro r hr
    rfl
  · exact h.counter
  · exact h.plus
  · exact h.minus
  · exact h.memoryFrame
  · exact h.indexFrame
  · exact h.realFrame

end NLARootQuotientFFTFusedButterfly
end
