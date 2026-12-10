module

public import SpectralRegularisation.Implementation.FastL1TreeParentRuntimeWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryDataWork

@[expose] public section

/-! The actual parent operation propagates the right valid boundary or
the left boundary when the right subtree is empty. No sorted-tree oracle
is introduced here; ordering/leaf validity is established by construction. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentCorrect
open DeterministicSpectralRegularisation NLARealRegisterFrames NLAFastL1Record
  NLAFastL1TreeParentMachine NLAFastL1TreeParentRuntime NLAFastL1TreeBoundaryData

theorem keeps_index (i : ℕ) (hi : i<114473 ∨ 114480 ≤ i) : programKeepsIndex parentProgram i := by
  simp [programKeepsIndex,parentProgram,Instruction.indexDestination]
  omega

theorem real_writes : programRealWritesBelow parentProgram 5 := by
  unfold programRealWritesBelow
  decide

theorem exact_memory (s : MachineState) :
    (finalState s).memory=put s.memory (s.indices 114472) (s.memory (sourceFor s))
      (s.memory (sourceFor s+1)) (s.memory (sourceFor s+2)) := by
  simp [finalState,written,loaded,selected,readyState,put]

theorem parentProgram_correct (s : MachineState) (hp : s.pc=0)
    (left right destination : ℕ) (l r : Option Record)
    (hL : s.indices 114470=left) (hR : s.indices 114471=right)
    (hD : s.indices 114472=destination)
    (hLeft : Boundary s.memory left l) (hRight : Boundary s.memory right r) :
    ∃ final,execute parentProgram 16 s=some final ∧ Halted parentProgram final ∧
      Boundary final.memory destination (preferRight l r) ∧
      (∀ a,a<destination ∨ destination+3 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114473 ∨ 114480 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) := by
  have he:=parent_execute s hp
  have hm:=exact_memory s
  refine ⟨finalState s,he,halted _ rfl,?_,?_,?_,?_⟩
  · rw [hm,hD]
    cases r with
    | none =>
      have hZero : s.memory right=0:=hRight
      have hSource : sourceFor s=left:=by simp [sourceFor,hR,hL,hZero]
      rw [hSource]
      exact put_copy s.memory destination left l hLeft
    | some r =>
      have hOne : s.memory right=1:=hRight.1
      have hSource : sourceFor s=right:=by simp [sourceFor,hR,hOne]
      rw [hSource]
      exact put_copy s.memory destination right (some r) hRight
  · intro a ha;rw [hm,hD];exact put_outside _ _ _ _ _ a ha
  · intro i hi;exact execute_keeps_index parentProgram i 16 s _ (keeps_index i hi) he
  · exact execute_keeps_large_reals parentProgram 5 16 s _ real_writes he

end NLAFastL1TreeParentCorrect
end
