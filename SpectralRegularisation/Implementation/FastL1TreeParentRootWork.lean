module

public import SpectralRegularisation.Implementation.FastL1TreeParentLoopWork

@[expose] public section

/-! Full fixed descending parent builder. Its input leaf invariant is
established by the preceding actual zero/fill programs. Every parent,
address, guard and return is charged, with a linear clock and full frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentRoot
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode
  NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TopTwoCellData
  NLAFastL1TreeParentLoopProgram NLAFastL1TreeParentLoopData NLAFastL1TreeParentLoop

theorem keeps_index (i : ℕ)
    (hi : i<114470 ∨ (114480 ≤ i ∧ i<114484) ∨ 114496 ≤ i) :
    programKeepsIndex parentLoopProgram i := by
  simp [programKeepsIndex,parentLoopProgram,header,code,setupAssignments,prepareCode,
    prepareAssignments,parentCode,NLAFastL1TreeParentMachine.parentProgram,
    Instruction.indexDestination,relocateInstruction,instruction]
  omega

theorem real_writes : programRealWritesBelow parentLoopProgram 5 := by
  unfold programRealWritesBelow
  decide

theorem parentLoopProgram_correct (P treeBase : ℕ) (xs : List Record)
    (s : MachineState) (hp : s.pc=0) (hP : s.indices 114481=P)
    (hB : s.indices 114483=treeBase) (hLeaves : Boundaries P xs treeBase (P-1) s.memory) :
    ∃ ticks final,execute parentLoopProgram ticks s=some final ∧ Halted parentLoopProgram final ∧
      final.pc=35 ∧ Boundaries P xs treeBase 0 final.memory ∧
      (∀ a,a<treeBase ∨ treeBase+9*(P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ (f : ℕ → ℝ) i a b,Cell s.memory (treeBase+9*i) f a b →
        Cell final.memory (treeBase+9*i) f a b) ∧
      (∀ i,i<114470 ∨ (114480 ≤ i ∧ i<114484) ∨ 114496 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 28*(P-1)+7 := by
  let ready : MachineState:=run setupAssignments s
  have hpcReady : ready.pc=6:=by simp [ready,run_pc,hp,setupAssignments]
  obtain ⟨t,final,he,hh,hpc,hData,hOutside,hCells,ht⟩:=parent_suffix_correct (P-1) P treeBase xs ready
    hpcReady (setup_data P treeBase xs s hP hB hLeaves)
  have hAll : execute parentLoopProgram (6+t) s=some final:=by
    rw [execute_add,setup_execute s hp,Option.bind_some]
    exact he
  refine ⟨6+t,final,hAll,hh,hpc,hData.boundaries,?_,?_,?_,?_,by omega⟩
  · intro a ha
    exact (hOutside a ha).trans (congrFun (run_memory setupAssignments s) a)
  · intro f i a b hCell
    apply hCells f i a b
    change Cell (run setupAssignments s).memory (treeBase+9*i) f a b
    rw [run_memory]
    exact hCell
  · intro i hi;exact execute_keeps_index parentLoopProgram i (6+t) s final (keeps_index i hi) hAll
  · exact execute_keeps_large_reals parentLoopProgram 5 (6+t) s final real_writes hAll

end NLAFastL1TreeParentRoot
end
