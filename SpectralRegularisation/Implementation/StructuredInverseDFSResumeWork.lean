module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildReturnWork
public import SpectralRegularisation.Implementation.FiniteMemoryExecutionWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSResume
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnProgram
  NLAStructuredInverseDFSReturnTrace NLAStructuredInverseDFSProgram NLAStructuredInverseDFSBasicCalls
  NLAStructuredInverseDFSGuards NLAStructuredInverseDFSSubtreeModel NLAStructuredInverseDFSChildReturn

theorem resume_after_child {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N n w base stage cursor depth level : ℕ) (before child : MachineState)
    (hChild : SubtreeResult scheme n w (NLAStructuredInverseDFSLayout.childBase N n w base)
      (cursor+3) (depth+1) level before child)
    (hStack : cursor+3 ≤ base)
    (hWords : ∀ i < 3, before.memory (cursor+i)=([N,stage,n].getD i 0 : ℝ)) :
    ∃ ticks final, execute (controller scheme) ticks child=some final ∧
      final.pc=(if stage<2 then address scheme 6 else address scheme 7) ∧
      ticks ≤ 11*NLANaturalStackFrames.decodeWork [N,stage,n]+133 ∧
      Controls N n w base stage cursor depth final ∧ CacheValues N n w base final ∧
      final.memory=child.memory ∧
      (∀ i, 6100 ≤ i → final.indices i=child.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=child.registers i) := by
  obtain ⟨ticks,popped,he,hpc,ht,hControls,hCache,hm,hi,hr⟩ :=
    child_return scheme N n w base stage cursor depth level before child hChild hStack hWords
  let final : MachineState := {popped with pc:=(if stage<2 then address scheme 6 else address scheme 7)}
  have heGuard : execute (controller scheme) 1 popped=some final :=
    stage_guard_execute scheme stage popped hpc hControls.stage_eq hControls.two
  refine ⟨ticks+1,final,?_,rfl,by omega,?_,?_,hm,hi,hr⟩
  · rw [execute_add,he];exact heGuard
  · exact Controls.transfer_core N n w base stage cursor depth hControls (by intros;rfl)
  · exact hCache

theorem subtree_result_of_low_frame {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N w base cursor depth level ticks : ℕ) (before after : MachineState)
    (he : execute (controller scheme) ticks before=some after)
    (hpc : after.pc=address scheme 3)
    (hLeft : readRect after.memory base N N*readRect before.memory base N N=1)
    (hRight : readRect before.memory base N N*readRect after.memory base N N=1)
    (hEntry : EntryInputs N w base cursor depth after)
    (hm : ∀ x, x < base → (x < cursor ∨ cursor+3*level ≤ x) → after.memory x=before.memory x)
    (hi : ∀ i, 6100 ≤ i → after.indices i=before.indices i)
    (hr : ∀ i, 10 ≤ i → after.registers i=before.registers i) :
    SubtreeResult scheme N w base cursor depth level before after := by
  obtain ⟨stop,hStop⟩ := NLAFiniteMemoryExecution.execute_finite_high (controller scheme) ticks before after he
  refine ⟨hpc,hLeft,hRight,hEntry,?_,hi,hr⟩
  refine ⟨max stop (inputEnd N w base),le_max_right _ _,?_⟩
  intro x hx hStack
  rcases hx with hx|hx
  · exact hm x hx hStack
  · exact hStop x (le_trans (le_max_left _ _) hx)

end NLAStructuredInverseDFSResume

