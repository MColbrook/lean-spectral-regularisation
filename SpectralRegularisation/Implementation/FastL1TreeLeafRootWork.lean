module

public import SpectralRegularisation.Implementation.FastL1TreeLeafLoopWork

@[expose] public section

/-! Full fixed valid-leaf initializer. P is an ordinary caller word; the
outer tree constructor obtains it from the actual power-of-two producer.
Every setup, copy, address update, counter and final guard is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafRoot
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode
  NLAFastL1Record NLAFastL1RecordMemory NLAFastL1TreeBoundaryData NLAFastL1TreeLeafMemory
  NLAFastL1TreeLeafLoopProgram NLAFastL1TreeLeafLoopData NLAFastL1TreeLeafLoop

theorem keeps_index (i : ℕ)
    (hi : i<114470 ∨ (114476 ≤ i ∧ i<114484) ∨ 114490 ≤ i) :
    programKeepsIndex leafLoopProgram i := by
  simp [programKeepsIndex,leafLoopProgram,loopPrefix,code,setupAssignments,leafCode,
    NLAFastL1TreeLeafMachine.leafProgram,tail,Instruction.indexDestination,
    relocateInstruction,instruction]
  omega

theorem real_writes : programRealWritesBelow leafLoopProgram 3 := by
  unfold programRealWritesBelow
  decide

theorem leafLoopProgram_correct (xs : List Record) (source treeBase P : ℕ)
    (s : MachineState) (hp : s.pc=0) (hN : s.indices 114480=xs.length)
    (hP : s.indices 114481=P) (hS : s.indices 114482=source) (hB : s.indices 114483=treeBase)
    (hRead : ReadsRows s.memory source xs)
    (hSep : treeBase+9*(P-1)+9*xs.length ≤ source ∨ source+3*xs.length ≤ treeBase+9*(P-1)) :
    ∃ ticks final,execute leafLoopProgram ticks s=some final ∧ Halted leafLoopProgram final ∧
      final.pc=23 ∧ final.memory=writeLeaves s.memory (treeBase+9*(P-1)) xs ∧
      (∀ j<xs.length,Boundary final.memory (treeBase+9*(P-1)+9*j)
        (some (xs.getD j (mkRecord 0 0 0)))) ∧
      ReadsRows final.memory source xs ∧
      (∀ a,a<treeBase+9*(P-1) ∨ treeBase+9*(P-1)+9*xs.length ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114470 ∨ (114476 ≤ i ∧ i<114484) ∨ 114490 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 14*xs.length+10 := by
  let ready : MachineState:=run setupAssignments s
  have hpcReady : ready.pc=9:=by simp [ready,run_pc,hp,setupAssignments]
  obtain ⟨t,final,he,hh,hpc,hm,ht⟩:=leaf_suffix_correct xs source (treeBase+9*(P-1)) 0 ready hpcReady
    (setup_data xs source treeBase P s hN hP hS hB hRead) hSep
  have hAll : execute leafLoopProgram (9+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some]
    exact he
  have hMemory : final.memory=writeLeaves s.memory (treeBase+9*(P-1)) xs:=by
    simpa only [ready,run_memory] using hm
  refine ⟨9+t,final,hAll,hh,hpc,hMemory,?_,?_,?_,?_,?_,by omega⟩
  · intro j hj;rw [hMemory];exact writeLeaves_nth _ _ _ j hj
  · rw [hMemory];exact reads_writeLeaves _ _ _ xs xs hRead hSep
  · intro a ha;rw [hMemory];exact writeLeaves_outside _ _ _ a ha
  · intro i hi;exact execute_keeps_index leafLoopProgram i (9+t) s final (keeps_index i hi) hAll
  · exact execute_keeps_large_reals leafLoopProgram 3 (9+t) s final real_writes hAll

end NLAFastL1TreeLeafRoot
end
