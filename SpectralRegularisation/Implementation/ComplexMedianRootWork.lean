module

public import SpectralRegularisation.Implementation.ComplexMedianExecutionWork

@[expose] public section

/-! Caller and logical-label interfaces for the actual fixed median code.
Logical values need not be injective. The source words are preserved and
both returned coordinates are proved to equal the computed median centre.
The nonempty-list and fresh four-array-arena requirements remain explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexMedianRoot
open DeterministicSpectralRegularisation NLAComplexMedianProgram NLAComplexMedianExecution
  NLAComplexProjectionMemory

theorem median_in_caller (before after : Program) (stop : Instruction)
    (source arena : ℕ) (xs : List ℂ) (hPos : 0 < xs.length)
    (s : MachineState) (hpc : s.pc=before.length) (hN : s.indices 0=xs.length)
    (hS : s.indices 15=source) (hA : s.indices 16=arena)
    (hRead : ReadsComplex s.memory source xs) (hFresh : source+2*xs.length ≤ arena) :
    ∃ ticks final, execute (embedProgram before medianProgram after stop) ticks s=some final ∧
      (embedProgram before medianProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+152 ∧ final.indices 0=xs.length ∧
      final.indices 15=source ∧ final.indices 16=arena ∧
      final.registers 8=(NLACoordinateMedian.centre xs).re ∧
      final.registers 9=(NLACoordinateMedian.centre xs).im ∧ ReadsComplex final.memory source xs ∧
      (∀ a, (a < arena ∨ arena+4*xs.length ≤ a) → final.memory a=s.memory a) ∧
      (∀ r, 5111 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r=s.registers r) ∧
      ticks ≤ 2*(Nat.clog 2 xs.length*(36*xs.length+7))+12*xs.length+51 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hpcR,hNF,hSF,hAF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩:=
    medianProgram_correct source arena xs hPos initial rfl hN hS hA hRead hFresh
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before medianProgram after stop ticks initial result he
  rw [hStart] at hTrace
  refine ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before medianProgram after stop result hh,?_,
    hNF,hSF,hAF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩
  change before.length+result.pc=before.length+152
  rw [hpcR]

theorem median_labelled_in_caller {α : Type*} (values : α → ℂ) (labels : List α)
    (hPos : 0 < labels.length) (before after : Program) (stop : Instruction)
    (source arena : ℕ) (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 0=labels.length) (hS : s.indices 15=source) (hA : s.indices 16=arena)
    (hRead : ReadsComplex s.memory source (labels.map values)) (hFresh : source+2*labels.length ≤ arena) :
    ∃ ticks final, execute (embedProgram before medianProgram after stop) ticks s=some final ∧
      (embedProgram before medianProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+152 ∧ final.indices 0=labels.length ∧
      final.indices 15=source ∧ final.indices 16=arena ∧
      (⟨final.registers 8,final.registers 9⟩ : ℂ)=NLACoordinateMedian.centre (labels.map values) ∧
      ReadsComplex final.memory source (labels.map values) ∧
      (∀ a, (a < arena ∨ arena+4*labels.length ≤ a) → final.memory a=s.memory a) ∧
      (∀ r, 5111 ≤ r → final.indices r=s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r=s.registers r) ∧
      ticks ≤ 2*(Nat.clog 2 labels.length*(36*labels.length+7))+12*labels.length+51 := by
  obtain ⟨ticks,final,he,hStop,hpcF,hNF,hSF,hAF,hRe,hIm,hSource,hOut,hIndex,hReal,ht⟩:=
    median_in_caller before after stop source arena (labels.map values)
      (by simpa only [List.length_map] using hPos) s hpc
      (by simpa only [List.length_map] using hN) hS hA hRead
      (by simpa only [List.length_map] using hFresh)
  refine ⟨ticks,final,he,hStop,hpcF,?_,hSF,hAF,?_,hSource,?_,hIndex,hReal,?_⟩
  · simpa only [List.length_map] using hNF
  · apply Complex.ext
    · exact hRe
    · exact hIm
  · simpa only [List.length_map] using hOut
  · simpa only [List.length_map] using ht

end NLAComplexMedianRoot
end
