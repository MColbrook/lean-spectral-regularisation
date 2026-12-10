module

public import SpectralRegularisation.Implementation.FastL1RecordMergePassLoopWork

@[expose] public section

/-! Typed record port of RealMergePassRoot (attributed control).
Complete fixed merge pass from ordinary source words and arbitrary
scratch, with the source retained, exact destination words, caller control,
outside-memory frames and a linear total operation count. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassRoot
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergePassProgram
  NLAFastL1RecordMergePassLoop NLAMergePass

theorem passProgram_correct (width source destination : ℕ) (xs : List Record)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ Halted passProgram final ∧
      final.pc=67 ∧ final.memory=writeRows s.memory destination (mergePass width xs) ∧
      final.indices 114354=xs.length ∧
      ReadsRows final.memory destination (mergePass width xs) ∧ ReadsRows final.memory source xs ∧
      (∀ x, x<destination ∨ destination+3*xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, i<114320 ∨ (114343 ≤ i ∧ i < 114360 ∧ i≠114354) ∨ 114370 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧ ticks≤64*xs.length+2 := by
  let entered : MachineState:={s with pc:=1,indices:=Function.update s.indices 114354 0}
  have heEnter : execute passProgram 1 s=some entered:=pass_enter s hpc
  obtain ⟨ticks,final,he,hhpc,hh,hm,hoff,hf,hr,hReadFinal,ht⟩:=
    pass_suffix_correct width source destination 0 xs hWidth entered rfl (by omega)
      (by simpa [entered] using hN) (by simpa [entered] using hW)
      (by simpa [entered] using hSource) (by simpa [entered] using hDestination)
      (by simp [entered]) hRead hSeparate
  have hMemory : final.memory=writeRows s.memory destination (mergePass width xs) := by
    simpa [entered] using hm
  refine ⟨1+ticks,final,?_,hh,hhpc,hMemory,hoff,?_,hReadFinal,?_,?_,hr,by omega⟩
  · rw [execute_add,heEnter,Option.bind_some]
    exact he
  · intro j hj
    rw [hMemory]
    exact readsRows_writeRows _ _ _ j hj
  · intro x hx
    rw [hMemory]
    exact writeRows_outside _ _ _ x (by simpa only [mergePass_length] using hx)
  · intro i hi
    rw [hf i hi]
    exact Function.update_of_ne (by omega : i≠114354) _ _

theorem pass_in_caller (before after : Program) (stop : Instruction)
    (width source destination : ℕ) (xs : List Record) (hWidth : 0<width)
    (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final, execute (embedProgram before passProgram after stop) ticks s=some final ∧
      (embedProgram before passProgram after stop)[final.pc]?=some stop ∧
      final.memory=writeRows s.memory destination (mergePass width xs) ∧
      final.indices 114354=xs.length ∧
      ReadsRows final.memory destination (mergePass width xs) ∧ ReadsRows final.memory source xs ∧
      (∀ x, x<destination ∨ destination+3*xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, i<114320 ∨ (114343 ≤ i ∧ i < 114360 ∧ i≠114354) ∨ 114370 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧ ticks≤64*xs.length+2 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hhpc,hm,hoff,hD,hS,hOut,hI,hR,ht⟩:=
    passProgram_correct width source destination xs hWidth initial rfl hN hW hSource hDestination hRead hSeparate
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before passProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before passProgram after stop result hh,hm,hoff,hD,hS,hOut,hI,hR,ht⟩

end NLAFastL1RecordMergePassRoot
end
