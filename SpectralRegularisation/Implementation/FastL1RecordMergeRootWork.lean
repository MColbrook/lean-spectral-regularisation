module

public import SpectralRegularisation.Implementation.FastL1RecordMergeLoopWork
public import SpectralRegularisation.Implementation.FastL1RecordMergeAuditWork

@[expose] public section

/-! Full fixed-code typed merge, including all setup and final guards.
The inputs are ordinary three-word record spans. Source spans may alias;
the destination span must be disjoint from each source span. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeRoot
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeData NLAFastL1RecordMergeLoop
  NLAFastL1RecordMergeAudit

theorem mergeProgram_correct (xs ys : List Record) (left right destination : ℕ)
    (s : MachineState) (hp : s.pc=0)
    (hN : s.indices 114320=xs.length) (hM : s.indices 114321=ys.length)
    (hL : s.indices 114322=left) (hR : s.indices 114323=right)
    (hD : s.indices 114324=destination)
    (hReadL : ReadsRows s.memory left xs) (hReadR : ReadsRows s.memory right ys)
    (hSepL : destination+3*(xs.length+ys.length) ≤ left ∨ left+3*xs.length ≤ destination)
    (hSepR : destination+3*(xs.length+ys.length) ≤ right ∨ right+3*ys.length ≤ destination) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ Halted mergeProgram final ∧
      final.memory=writeRows s.memory destination (List.merge xs ys (fun u v=>decide (u≤v))) ∧
      ReadsRows final.memory destination (List.merge xs ys (fun u v=>decide (u≤v))) ∧
      (∀ a,a<destination ∨ destination+3*(xs.length+ys.length) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114330 ∨ 114343 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,6 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 32*(xs.length+ys.length)+13 := by
  have hData:=setup_data xs ys left right destination s hN hM hL hR hD hReadL hReadR
  obtain ⟨t,final,he,hh,hm,ht⟩:=merge_suffix_correct xs ys left right destination 0
    (setupState s) rfl hData hSepL hSepR
  have hAll : execute mergeProgram (12+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some];exact he
  have hMemory : final.memory=writeRows s.memory destination
      (List.merge xs ys (fun u v=>decide (u≤v))) := hm
  have hFrames:=execution_frames s final (12+t) hAll
  refine ⟨12+t,final,hAll,hh,hMemory,?_,?_,hFrames.1,hFrames.2,by omega⟩
  · rw [hMemory];exact readsRows_writeRows _ _ _
  · intro a ha
    rw [hMemory]
    exact writeRows_outside _ _ _ a (by simpa only [List.length_merge] using ha)

theorem merge_in_caller (before after : Program) (stop : Instruction)
    (xs ys : List Record) (left right destination : ℕ) (s : MachineState)
    (hp : s.pc=before.length)
    (hN : s.indices 114320=xs.length) (hM : s.indices 114321=ys.length)
    (hL : s.indices 114322=left) (hR : s.indices 114323=right)
    (hD : s.indices 114324=destination)
    (hReadL : ReadsRows s.memory left xs) (hReadR : ReadsRows s.memory right ys)
    (hSepL : destination+3*(xs.length+ys.length) ≤ left ∨ left+3*xs.length ≤ destination)
    (hSepR : destination+3*(xs.length+ys.length) ≤ right ∨ right+3*ys.length ≤ destination) :
    ∃ ticks final,execute (embedProgram before mergeProgram after stop) ticks s=some final ∧
      (embedProgram before mergeProgram after stop)[final.pc]?=some stop ∧
      final.memory=writeRows s.memory destination (List.merge xs ys (fun u v=>decide (u≤v))) ∧
      ReadsRows final.memory destination (List.merge xs ys (fun u v=>decide (u≤v))) ∧
      (∀ a,a<destination ∨ destination+3*(xs.length+ys.length) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114330 ∨ 114343 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,6 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 32*(xs.length+ys.length)+13 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hm,hReads,hOut,hI,hRls,ht⟩:=mergeProgram_correct xs ys left right destination
    initial rfl hN hM hL hR hD hReadL hReadR hSepL hSepR
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before mergeProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before mergeProgram after stop result hh,hm,hReads,hOut,hI,hRls,ht⟩

end NLAFastL1RecordMergeRoot
end
