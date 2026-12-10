module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellMachineWork
public import SpectralRegularisation.Implementation.FastL1TopTwoQueryMachineWork

@[expose] public section

/-! The same point value and original-label cast persist across every
node call. The loop need not reload or decode either at each tree level. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoPointFrames
open DeterministicSpectralRegularisation NLARealRegisterFrames

theorem update_keeps_point (i : ℕ) (hi : i=6 ∨ i=7) :
    programKeepsReal NLAFastL1TopTwoCellMachine.updateProgram i := by
  rcases hi with rfl|rfl <;> unfold programKeepsReal <;> decide

theorem query_keeps_point (i : ℕ) (hi : i=6 ∨ i=7) :
    programKeepsReal NLAFastL1TopTwoQueryMachine.queryProgram i := by
  rcases hi with rfl|rfl <;> unfold programKeepsReal <;> decide

theorem update_execution_point (s final : MachineState) (ticks : ℕ)
    (he : execute NLAFastL1TopTwoCellMachine.updateProgram ticks s=some final) :
    final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 := by
  exact ⟨execute_keeps_real _ 6 ticks s final (update_keeps_point 6 (Or.inl rfl)) he,
    execute_keeps_real _ 7 ticks s final (update_keeps_point 7 (Or.inr rfl)) he⟩

theorem query_execution_point (s final : MachineState) (ticks : ℕ)
    (he : execute NLAFastL1TopTwoQueryMachine.queryProgram ticks s=some final) :
    final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 := by
  exact ⟨execute_keeps_real _ 6 ticks s final (query_keeps_point 6 (Or.inl rfl)) he,
    execute_keeps_real _ 7 ticks s final (query_keeps_point 7 (Or.inr rfl)) he⟩

end NLAFastL1TopTwoPointFrames
end
