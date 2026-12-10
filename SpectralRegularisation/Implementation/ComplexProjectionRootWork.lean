module

public import SpectralRegularisation.Implementation.ComplexProjectionLoopWork
public import SpectralRegularisation.Implementation.RealMergeMemoryWork

@[expose] public section

/-! Ordinary real-array outputs and caller frames for the executed complex
coordinate projector. All real and imaginary words are derived from actual
reads of the original array; scratch is arbitrary. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexProjectionRoot
open DeterministicSpectralRegularisation NLAComplexProjectionMachine
  NLAComplexProjectionMemory NLAComplexProjectionData NLAComplexProjectionLoop
  NLARealMergeMemory

theorem map_re_getD (xs : List ℂ) (j : ℕ) :
    (xs.map Complex.re).getD j 0=(xs.getD j 0).re := by
  induction xs generalizing j with
  | nil => simp
  | cons z xs ih => cases j <;> simp_all

theorem map_im_getD (xs : List ℂ) (j : ℕ) :
    (xs.map Complex.im).getD j 0=(xs.getD j 0).im := by
  induction xs generalizing j with
  | nil => simp
  | cons z xs ih => cases j <;> simp_all

theorem projectProgram_correct (source realBase imagBase : ℕ) (xs : List ℂ)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=xs.length)
    (hS : s.indices 15=source) (hRBase : s.indices 16=realBase)
    (hIBase : s.indices 17=imagBase) (hRead : ReadsComplex s.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase)
    (hSeparate : realBase+xs.length ≤ imagBase ∨ imagBase+xs.length ≤ realBase) :
    ∃ ticks final, execute projectProgram ticks s=some final ∧ Halted projectProgram final ∧
      final.pc=15 ∧ final.indices 0=xs.length ∧
      Reads final.memory realBase (xs.map Complex.re) ∧
      Reads final.memory imagBase (xs.map Complex.im) ∧
      ReadsComplex final.memory source xs ∧
      (∀ x, (x < realBase ∨ realBase+xs.length ≤ x) →
        (x < imagBase ∨ imagBase+xs.length ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 10*xs.length+6 := by
  obtain ⟨ticks,final,he,hh,hpcF,hNF,hD,ht⟩:=
    projectProgram_execute source realBase imagBase xs s hpc hN hS hRBase hIBase hRead hR hI
  refine ⟨ticks,final,he,hh,hpcF,hNF,?_,?_,?_,?_,?_,hD.registersFrame,ht⟩
  · intro j hj
    rw [hD.memory_eq,map_re_getD]
    exact projected_re s.memory realBase imagBase xs xs.length le_rfl hSeparate j (by simpa using hj)
  · intro j hj
    rw [hD.memory_eq,map_im_getD]
    exact projected_im s.memory realBase imagBase xs xs.length le_rfl hSeparate j (by simpa using hj)
  · rw [hD.memory_eq]
    exact projected_preserves_source s.memory source realBase imagBase xs xs.length le_rfl hR hI hRead
  · intro x hXR hXI
    rw [hD.memory_eq]
    exact projected_outside s.memory realBase imagBase xs xs.length x hXR hXI
  · intro i hi
    exact hD.indicesFrame i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem project_in_caller (before after : Program) (stop : Instruction)
    (source realBase imagBase : ℕ) (xs : List ℂ) (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 0=xs.length) (hS : s.indices 15=source) (hRBase : s.indices 16=realBase)
    (hIBase : s.indices 17=imagBase) (hRead : ReadsComplex s.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase)
    (hSeparate : realBase+xs.length ≤ imagBase ∨ imagBase+xs.length ≤ realBase) :
    ∃ ticks final, execute (embedProgram before projectProgram after stop) ticks s=some final ∧
      (embedProgram before projectProgram after stop)[final.pc]?=some stop ∧
      final.indices 0=xs.length ∧
      Reads final.memory realBase (xs.map Complex.re) ∧
      Reads final.memory imagBase (xs.map Complex.im) ∧ ReadsComplex final.memory source xs ∧
      (∀ x, (x < realBase ∨ realBase+xs.length ≤ x) →
        (x < imagBase ∨ imagBase+xs.length ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 10*xs.length+6 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,_,hNF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩:=
    projectProgram_correct source realBase imagBase xs initial rfl hN hS hRBase hIBase hRead hR hI hSeparate
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before projectProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before projectProgram after stop result hh,hNF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩

end NLAComplexProjectionRoot
end
