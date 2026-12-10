module

public import SpectralRegularisation.Implementation.RealMergeLoopWork

@[expose] public section

/-! One fixed24-entry merge program from ordinary stored real arrays. The
two source spans may alias each other; the complete output is disjoint
from each. Zero lengths and arbitrary scratch are included. Full setup,
every comparison/read/write/counter and the final guard are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeRoot
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARealMergeMachine
  NLARealMergeMemory NLARealMergeData NLARealMergeLoop

theorem merge_real_writes : programRealWritesBelow mergeProgram 2 := by
  unfold programRealWritesBelow
  decide

theorem merge_keeps_count (i : ℕ) (hi : i=0 ∨ i=1) : programKeepsIndex mergeProgram i := by
  rcases hi with rfl|rfl <;> unfold programKeepsIndex <;> decide

theorem mergeProgram_correct (xs ys : List ℝ) (left right destination : ℕ)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 0=xs.length) (hM : s.indices 1=ys.length)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hDestination : s.indices 17=destination)
    (hReadL : Reads s.memory left xs) (hReadR : Reads s.memory right ys)
    (hSeparateL : destination+(xs.length+ys.length) ≤ left ∨ left+xs.length ≤ destination)
    (hSeparateR : destination+(xs.length+ys.length) ≤ right ∨ right+ys.length ≤ destination) :
    ∃ ticks final, execute mergeProgram ticks s=some final ∧ Halted mergeProgram final ∧
      final.memory=writeList s.memory destination (List.merge xs ys (fun u v => decide (u≤v))) ∧
      (∀ j < xs.length+ys.length,
        final.memory (destination+j)=(List.merge xs ys (fun u v => decide (u≤v))).getD j 0) ∧
      (∀ x, x < destination ∨ destination+(xs.length+ys.length) ≤ x → final.memory x=s.memory x) ∧
      final.indices 0=xs.length ∧ final.indices 1=ys.length ∧
      (∀ i, 11 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 11*(xs.length+ys.length)+10 := by
  have hData : MergeData xs ys left right destination 0 (setupState s) := by
    simp [MergeData,setupState,hN,hM,hLeft,hRight,hDestination,hReadL,hReadR]
  obtain ⟨ticks,final,he,hh,hm,ht⟩:=merge_suffix_correct xs ys left right destination 0
    (setupState s) rfl hData hSeparateL hSeparateR
  have heAll : execute mergeProgram (9+ticks) s=some final := by
    rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  have hMemory : final.memory=writeList s.memory destination
      (List.merge xs ys (fun u v => decide (u≤v))) := hm
  refine ⟨9+ticks,final,heAll,hh,hMemory,?_,?_,?_,?_,?_,?_,by omega⟩
  · intro j hj
    rw [hMemory]
    exact writeList_inside _ _ _ j (by simpa using hj)
  · intro x hx
    rw [hMemory]
    exact writeList_outside _ _ _ x (by simpa using hx)
  · exact (execute_keeps_index mergeProgram 0 (9+ticks) s final
      (merge_keeps_count 0 (Or.inl rfl)) heAll).trans hN
  · exact (execute_keeps_index mergeProgram 1 (9+ticks) s final
      (merge_keeps_count 1 (Or.inr rfl)) heAll).trans hM
  · exact execute_keeps_large_indices mergeProgram 11 (9+ticks) s final mergeProgram_index_writes heAll
  · exact execute_keeps_large_reals mergeProgram 2 (9+ticks) s final merge_real_writes heAll

theorem merge_in_caller (before after : Program) (stop : Instruction)
    (xs ys : List ℝ) (left right destination : ℕ) (s : MachineState)
    (hpc : s.pc=before.length)
    (hN : s.indices 0=xs.length) (hM : s.indices 1=ys.length)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hDestination : s.indices 17=destination)
    (hReadL : Reads s.memory left xs) (hReadR : Reads s.memory right ys)
    (hSeparateL : destination+(xs.length+ys.length) ≤ left ∨ left+xs.length ≤ destination)
    (hSeparateR : destination+(xs.length+ys.length) ≤ right ∨ right+ys.length ≤ destination) :
    ∃ ticks final, execute (embedProgram before mergeProgram after stop) ticks s=some final ∧
      (embedProgram before mergeProgram after stop)[final.pc]?=some stop ∧
      final.memory=writeList s.memory destination (List.merge xs ys (fun u v => decide (u≤v))) ∧
      (∀ j < xs.length+ys.length,
        final.memory (destination+j)=(List.merge xs ys (fun u v => decide (u≤v))).getD j 0) ∧
      (∀ x, x < destination ∨ destination+(xs.length+ys.length) ≤ x → final.memory x=s.memory x) ∧
      final.indices 0=xs.length ∧ final.indices 1=ys.length ∧
      (∀ i, 11 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 11*(xs.length+ys.length)+10 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hm,hw,hOutside,hNF,hMF,hIndices,hReals,ht⟩:=
    mergeProgram_correct xs ys left right destination initial rfl hN hM hLeft hRight
      hDestination hReadL hReadR hSeparateL hSeparateR
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hExec:=embedProgram_execute before mergeProgram after stop ticks initial result he
  rw [hStart] at hExec
  exact ⟨ticks,relocateState before.length result,hExec,
    embedProgram_halt_target before mergeProgram after stop result hh,hm,hw,hOutside,
    hNF,hMF,hIndices,hReals,ht⟩

end NLARealMergeRoot
end
