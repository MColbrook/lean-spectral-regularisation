module

public import SpectralRegularisation.Implementation.RealMergePassLoopWork

@[expose] public section

/-! Complete fixed merge pass from ordinary source words and arbitrary
scratch, with the source retained, exact destination words, caller control,
outside-memory frames and a linear total operation count. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassRoot
open DeterministicSpectralRegularisation NLARealMergeMemory NLARealMergePassProgram
  NLARealMergePassLoop NLAMergePass

theorem passProgram_correct (width source destination : ℕ) (xs : List ℝ)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 5000=xs.length) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ Halted passProgram final ∧
      final.pc=41 ∧ final.memory=writeList s.memory destination (mergePass width xs) ∧
      final.indices 5004=xs.length ∧
      Reads final.memory destination (mergePass width xs) ∧ Reads final.memory source xs ∧
      (∀ x, x<destination ∨ destination+xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, (20 ≤ i ∧ i < 5010 ∧ i≠5004) ∨ 5014 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧ ticks≤36*xs.length+2 := by
  let entered : MachineState:={s with pc:=1,indices:=Function.update s.indices 5004 0}
  have heEnter : execute passProgram 1 s=some entered:=pass_enter s hpc
  obtain ⟨ticks,final,he,hhpc,hh,hm,hoff,hf,hr,hReadFinal,ht⟩:=
    pass_suffix_correct width source destination 0 xs hWidth entered rfl (by omega)
      (by simpa [entered] using hN) (by simpa [entered] using hW)
      (by simpa [entered] using hSource) (by simpa [entered] using hDestination)
      (by simp [entered]) hRead hSeparate
  have hMemory : final.memory=writeList s.memory destination (mergePass width xs) := by
    simpa [entered] using hm
  refine ⟨1+ticks,final,?_,hh,hhpc,hMemory,hoff,?_,hReadFinal,?_,?_,hr,by omega⟩
  · rw [execute_add,heEnter,Option.bind_some]
    exact he
  · intro j hj
    rw [hMemory]
    exact writeList_inside _ _ _ j hj
  · intro x hx
    rw [hMemory]
    exact writeList_outside _ _ _ x (by simpa only [mergePass_length] using hx)
  · intro i hi
    rw [hf i hi]
    exact Function.update_of_ne (by omega : i≠5004) _ _

theorem pass_in_caller (before after : Program) (stop : Instruction)
    (width source destination : ℕ) (xs : List ℝ) (hWidth : 0<width)
    (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 5000=xs.length) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute (embedProgram before passProgram after stop) ticks s=some final ∧
      (embedProgram before passProgram after stop)[final.pc]?=some stop ∧
      final.memory=writeList s.memory destination (mergePass width xs) ∧
      final.indices 5004=xs.length ∧
      Reads final.memory destination (mergePass width xs) ∧ Reads final.memory source xs ∧
      (∀ x, x<destination ∨ destination+xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, (20 ≤ i ∧ i < 5010 ∧ i≠5004) ∨ 5014 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧ ticks≤36*xs.length+2 := by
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

end NLARealMergePassRoot
end
