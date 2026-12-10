module

/- The fixed scan terminates from ordinary bounds and endpoint memory, and
   charges initialization, every failed/successful test and the final guard. -/
public import SpectralRegularisation.Implementation.AnnulusGapScanLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapScanRoot
open DeterministicSpectralRegularisation NLAAnnulusGapScanMachine NLAAnnulusGapScanData NLAAnnulusGapScanLoop

theorem gapProgram_correct (g h left right : ℕ) (psi : ℝ) (hg : g≤h+1)
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs g h left right psi s) :
    ∃ ticks final,execute gapProgram ticks s=some final ∧ Halted gapProgram final ∧
      final.pc=15 ∧ Completed g h left right psi s final ∧ ticks≤9*(h+1-g)+6 := by
  have hInit := setup_execute s hpc
  obtain ⟨tl,final,hLoop,hHalt,hPc,hDone,hClock⟩ := iterate g h left right psi s
    (h+1-g) g (by omega) le_rfl (setupState s) rfl (initial_invariant g h left right psi s hInput)
  refine ⟨5+tl,final,?_,hHalt,hPc,hDone,by omega⟩
  rw [execute_add,hInit,Option.bind_some,hLoop]

theorem gapProgram_in_caller (before after : Program) (stop : Instruction)
    (g h left right : ℕ) (psi : ℝ) (hg : g≤h+1)
    (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs g h left right psi s) :
    ∃ ticks final,execute (embedProgram before gapProgram after stop) ticks s=some final ∧
      (embedProgram before gapProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+15 ∧
      Completed g h left right psi s final ∧ ticks≤9*(h+1-g)+6 := by
  let start : MachineState := {s with pc:=0}
  have hStartInput : Inputs g h left right psi start :=
    ⟨hInput.lower,hInput.upper,hInput.leftBase,hInput.rightBase,hInput.factor⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hDone,hClock⟩ :=
    gapProgram_correct g h left right psi hg start rfl hStartInput
  have hStart : relocateState before.length start=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before gapProgram after stop ticks start result hRun
  rw [hStart] at hCall
  have hComplete := completed_relocate g h left right before.length before.length psi start result hDone
  rw [hStart] at hComplete
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before gapProgram after stop result hHalt,
    congrArg (before.length+·) hPc,hComplete,hClock⟩

end NLAAnnulusGapScanRoot
end
