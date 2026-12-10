module

public import SpectralRegularisation.Implementation.FastL1TreePrefixProgramWork

@[expose] public section

/-! Whole-program write audit. The arbitrary original-label cast and
query key survive every subtree query and accumulator operation. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixAudit
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode
  NLAFastL1TreePrefixProgram

theorem keeps_index (i : ℕ)
    (hi : i<114410 ∨ (114411 ≤ i ∧ i<114421) ∨ (114429 ≤ i ∧ i<114602) ∨ 114615 ≤ i) :
    programKeepsIndex prefixProgram i := by
  simp [programKeepsIndex,prefixProgram,queryHeader,code,setupAssignments,route,queryCode,
    NLAFastL1TopTwoQueryMachine.queryProgram,accumulateCode,
    NLAFastL1MinimumAccumulatorMachine.accumulateProgram,finishCode,Instruction.indexDestination,
    relocateInstruction,instruction]
  omega

theorem real_writes : programRealWritesBelow prefixProgram 18 := by
  unfold programRealWritesBelow
  decide

theorem keeps_point (i : ℕ) (hi : i=7 ∨ i=14) : programKeepsReal prefixProgram i := by
  rcases hi with rfl|rfl <;> unfold programKeepsReal <;> decide

theorem execution_frames (s final : MachineState) (ticks : ℕ)
    (he : execute prefixProgram ticks s=some final) :
    (∀ i,i<114410 ∨ (114411 ≤ i ∧ i<114421) ∨ (114429 ≤ i ∧ i<114602) ∨ 114615 ≤ i →
      final.indices i=s.indices i) ∧
    (∀ i,18 ≤ i → final.registers i=s.registers i) ∧
    final.registers 7=s.registers 7 ∧ final.registers 14=s.registers 14 := by
  exact ⟨fun i hi=>execute_keeps_index prefixProgram i ticks s final (keeps_index i hi) he,
    execute_keeps_large_reals prefixProgram 18 ticks s final real_writes he,
    execute_keeps_real prefixProgram 7 ticks s final (keeps_point 7 (Or.inl rfl)) he,
    execute_keeps_real prefixProgram 14 ticks s final (keeps_point 14 (Or.inr rfl)) he⟩

end NLAFastL1TreePrefixAudit
end
