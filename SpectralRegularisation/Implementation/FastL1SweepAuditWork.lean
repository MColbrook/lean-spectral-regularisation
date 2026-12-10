module

public import SpectralRegularisation.Implementation.FastL1SweepProgramWork

@[expose] public section

/-! Whole sweep frames, including explicit accounting for the decoder's
low Nat0..4 writes. Those five words are cached/restored once by the raw
outer program. Root Nat115xxx and every REAL register at least24 remain
framed. Certificates are factored by fixed code block at default caps. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepAudit
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode NLAFastL1SweepProgram

def KeptIndex (i : ℕ) : Prop:=5 ≤ i ∧
  (i<114410 ∨ (114429 ≤ i ∧ i<114502) ∨ (114514 ≤ i ∧ i<114602) ∨
    (114615 ≤ i ∧ i<114703) ∨ 114714 ≤ i)

theorem keeps_index (i : ℕ) (hi : KeptIndex i) : programKeepsIndex sweepProgram i := by
  simp only [programKeepsIndex,sweepProgram,List.all_append,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals simp [sweepHeader,code,setupAssignments,firstRoute,insertCode,
    NLAFastL1TreeInsertProgram.insertProgram,NLAFastL1TreeInsertProgram.header,
    NLAFastL1TreeInsertProgram.setupAssignments,NLAFastL1TreeInsertProgram.updateCode,
    NLAFastL1TopTwoCellMachine.updateProgram,NLAFastL1TreeInsertProgram.guideCode,
    insertReturn,queryLoad,prefixCode,NLAFastL1TreePrefixProgram.prefixProgram,
    NLAFastL1TreePrefixProgram.queryHeader,NLAFastL1TreePrefixProgram.setupAssignments,
    NLAFastL1TreePrefixProgram.route,NLAFastL1TreePrefixProgram.queryCode,
    NLAFastL1TopTwoQueryMachine.queryProgram,NLAFastL1TreePrefixProgram.accumulateCode,
    NLAFastL1MinimumAccumulatorMachine.accumulateProgram,NLAFastL1TreePrefixProgram.finishCode,
    decodeHeader,decoderCode,NLANaturalDecoder.decoderProgram,finishCode,relocateInstruction,instruction,
    Instruction.indexDestination]
  all_goals simp only [KeptIndex] at hi
  all_goals omega

theorem real_writes : programRealWritesBelow sweepProgram 24 := by
  unfold programRealWritesBelow
  simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  decide

theorem keeps_sign (i : ℕ) (hi : i=20 ∨ i=21 ∨ i=22) : programKeepsReal sweepProgram i := by
  rcases hi with rfl|rfl|rfl
  all_goals unfold programKeepsReal
  all_goals simp only [sweepProgram,List.all_append,Bool.and_eq_true]
  all_goals decide

theorem execution_frames (s final : MachineState) (ticks : ℕ)
    (he : execute sweepProgram ticks s=some final) :
    (∀ i,KeptIndex i → final.indices i=s.indices i) ∧
    (∀ i,24 ≤ i → final.registers i=s.registers i) ∧
    final.registers 20=s.registers 20 ∧ final.registers 21=s.registers 21 ∧ final.registers 22=s.registers 22 := by
  exact ⟨fun i hi=>execute_keeps_index sweepProgram i ticks s final (keeps_index i hi) he,
    execute_keeps_large_reals sweepProgram 24 ticks s final real_writes he,
    execute_keeps_real sweepProgram 20 ticks s final (keeps_sign 20 (Or.inl rfl)) he,
    execute_keeps_real sweepProgram 21 ticks s final (keeps_sign 21 (Or.inr (Or.inl rfl))) he,
    execute_keeps_real sweepProgram 22 ticks s final (keeps_sign 22 (Or.inr (Or.inr rfl))) he⟩

end NLAFastL1SweepAudit
end
