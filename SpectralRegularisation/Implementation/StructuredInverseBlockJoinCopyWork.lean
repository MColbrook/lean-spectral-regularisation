module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinCopy
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseBlockJoinProgram NLAStructuredInverseBlockJoinSetup
  NLAPositiveInverseOperations NLAPositiveInverseLayout NLAMatrixMemoryRefinement

theorem copy_slot_trace (n base sourceIndex source offset : ℕ) (s : MachineState)
    (h : Controls (n+n) n 0 base 0 0 s) (hSourceIndex : 4500 ≤ sourceIndex)
    (hSource : s.indices sourceIndex = source) (hBefore : source+2*n*n ≤ base) :
    ∃ ticks final, ChainExecution (copySources sourceIndex offset) s ticks final ∧
      ticks ≤ 12*n*n+14 ∧ Controls (n+n) n 0 base 0 0 final ∧
      readMatrix final.memory (slot base (n+n) offset) n = readMatrix s.memory source n ∧
      (∀ x, x < slot base (n+n) offset ∨ slot base (n+n) offset+2*n*n ≤ x →
        final.memory x = s.memory x) ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := copyArguments sourceIndex offset
  let ready := run args {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hArgs := copy_arguments_values n base sourceIndex offset s h hSourceIndex
  rw [hSource] at hArgs
  have hArgsFrame := copy_arguments_frame sourceIndex offset s
  have hReady : Controls (n+n) n 0 base 0 0 ready := Controls.transfer h hArgsFrame
  have hSeparate : source+2*n*n ≤ slot base (n+n) offset := by
    exact hBefore.trans (by simp [slot])
  obtain ⟨t,final,he,hh,hWords,hm,hCount,hi,ht⟩ :=
    copyWordsProgram_correct (2*n*n) source (slot base (n+n) offset) {ready with pc := 0}
      rfl hArgs.1 hArgs.2.1 hArgs.2.2 (Or.inr hSeparate)
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hValue := NLAStructuredSchurUpdateWords.rectangular_copy_values n n source
    (slot base (n+n) offset) ready.memory final.memory hWords
  rw [hmArgs] at hValue
  have hReal := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 t
    {ready with pc := 0} final (by rfl) he
  have tailTrace := ChainExecution.cons copyWordsProgram [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨args.length+1+(t+1+0),final,
    ChainExecution.cons (program args) _ s ready final args.length _ heArgs hhArgs tailTrace,
    ?_,Controls.transfer hReady (by intro i hlo hne;exact hi i (by omega)),hValue,?_,?_,?_⟩
  · simp only [args,copyArguments,NLAUniformPositiveInverseProgram.slotAssignments,List.length_append,
      List.length_cons,List.length_nil] at *
    nlinarith
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i (by omega) (by omega))
  · intro i hi';exact (hReal i hi').trans (congrFun hrArgs i)

theorem earlier_slot_frame (base n earlier later : ℕ) (before after : ℕ → ℝ)
    (hGap : earlier+2 ≤ later)
    (hm : ∀ x, x < slot base (n+n) later ∨ slot base (n+n) later+2*n*n ≤ x → after x = before x) :
    readMatrix after (slot base (n+n) earlier) n = readMatrix before (slot base (n+n) earlier) n := by
  apply NLAMatrixPaddingMemory.readMatrix_low_frame before after _ _ (slot base (n+n) later)
    (slot_gap base (n+n) n earlier later (by omega) hGap)
  intro x hx
  exact hm x (Or.inl hx)

end NLAStructuredInverseBlockJoinCopy
