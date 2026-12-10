module

/- The fixed20-entry scan-and-midpoint program constructs its own scan trace.
   The intermediate Completed witness is derived, never an input. Scratch3
   changes in the midpoint stage; final real registers>=4 are preserved. -/
public import SpectralRegularisation.Implementation.AnnulusGapCircleProgramWork
public import SpectralRegularisation.Implementation.AnnulusGapScanRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapCircleExecution
open DeterministicSpectralRegularisation NLAAnnulusGapScanMachine NLAAnnulusGapScanData
  NLAAnnulusGapScanRoot NLAAnnulusGapCircleProgram

theorem circleProgram_correct (g h left right : ℕ) (psi : ℝ) (hg : g≤h+1)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs g h left right psi initial) :
    ∃ ticks middle final,execute circleProgram ticks initial=some final ∧ Halted circleProgram final ∧
      final.pc=19 ∧ ticks≤9*(h+1-g)+10 ∧ Completed g h left right psi initial middle ∧
      final.memory=initial.memory ∧ final.indices=middle.indices ∧
      final.registers 2=(middle.registers 0+middle.registers 1)/2 ∧
      (∀ i,i≠2 → i≠3 → final.registers i=middle.registers i) ∧
      (∀ i,4 ≤ i → final.registers i=initial.registers i) ∧
      (∀ i,i≤2 ∨ 20 ≤ i → final.indices i=initial.indices i) := by
  obtain ⟨ticks,middle,hRun,hHalt,hPc,hDone,hClock⟩ :=
    gapProgram_correct g h left right psi hg initial hpc hInput
  obtain ⟨final,hFull,hFinalHalt,hFinalPc,hValue,hMemory,hIndices,hRegisters⟩ :=
    finish_gap initial middle ticks hRun hHalt
  refine ⟨ticks+4,middle,final,hFull,hFinalHalt,?_,by omega,hDone,
    hMemory.trans hDone.memory,hIndices,hValue,hRegisters,?_,?_⟩
  · simpa only [gapProgram_length] using hFinalPc
  · intro i hi
    exact (hRegisters i (by omega) (by omega)).trans (hDone.realFrame i (by omega))
  · intro i hi
    exact (congrFun hIndices i).trans (hDone.indexFrame i hi)

end NLAAnnulusGapCircleExecution
end
