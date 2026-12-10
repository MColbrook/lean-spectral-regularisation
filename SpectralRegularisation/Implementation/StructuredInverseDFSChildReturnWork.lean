module

public import SpectralRegularisation.Implementation.StructuredInverseDFSSubtreeModelWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSChildReturn
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnProgram
  NLAStructuredInverseDFSReturnTrace NLAStructuredInverseDFSProgram NLAStructuredInverseDFSBasicCalls
  NLAStructuredInverseDFSGuards NLAStructuredInverseDFSSubtreeModel

theorem child_return {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N n w base stage cursor depth level : ℕ) (before child : MachineState)
    (hChild : SubtreeResult scheme n w (NLAStructuredInverseDFSLayout.childBase N n w base)
      (cursor+3) (depth+1) level before child)
    (hStack : cursor+3 ≤ base)
    (hWords : ∀ i < 3, before.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ)) :
    ∃ ticks final, execute (controller scheme) ticks child=some final ∧
      final.pc=address scheme 5 ∧ ticks ≤ 11*NLANaturalStackFrames.decodeWork [N,stage,n]+132 ∧
      Controls N n w base stage cursor depth final ∧ CacheValues N n w base final ∧
      final.memory=child.memory ∧
      (∀ i, 6100 ≤ i → final.indices i=child.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=child.registers i) := by
  let ready : MachineState := {child with pc:=address scheme 4}
  have heGuard : execute (controller scheme) 1 child=some ready := by
    simpa only [Nat.zero_lt_succ,ite_true] using
      return_guard_execute scheme (depth+1) child hChild.pc_eq hChild.entry.depth_eq hChild.entry.zero
  have hReady : ReturnInputs w (NLAStructuredInverseDFSLayout.childBase N n w base) cursor depth ready :=
    ⟨hChild.entry.width,hChild.entry.base_eq,hChild.entry.cursor_eq,hChild.entry.depth_eq,
      hChild.entry.zero,hChild.entry.one,hChild.entry.two⟩
  have hWordsReady : ∀ i < 3, ready.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ) := by
    intro i hi
    apply Eq.trans (hChild.low_frame scheme n w _ (cursor+3) (depth+1) level before child
      (cursor+i) ?_ (Or.inl (by omega)))
    · exact hWords i hi
    · have hb := NLAStructuredInverseDFSAssemblyFrames.inputEnd_le_child N n w base
      have hb0 : base ≤ inputEnd N w base := by dsimp only [inputEnd,inputNodes,inputV,inputU];omega
      omega
  obtain ⟨ticks,final,he,hpc,ht,hControls,hCache,hCaptured,hm,hi,hr⟩ :=
    return_execute scheme N n w base stage cursor depth ready rfl hReady hWordsReady
  refine ⟨1+ticks,final,?_,hpc,by omega,hControls,hCache,hm,hi,?_⟩
  · rw [execute_add,heGuard]
    exact he
  · intro i hlo
    exact hr i (by omega)

end NLAStructuredInverseDFSChildReturn

