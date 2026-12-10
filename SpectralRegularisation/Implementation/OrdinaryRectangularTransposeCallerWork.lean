module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeCaller
open DeterministicSpectralRegularisation NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeExecution

theorem transposeProgram_in_caller (before after : Program) (stop : Instruction)
    (rows cols source output : ℕ) (hSeparate : Separated rows cols source output)
    (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs rows cols source output s) :
    ∃ ticks final,execute (embedProgram before transposeProgram after stop) ticks s=some final ∧
      (embedProgram before transposeProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 6 ∧ ticks≤transposeClock rows cols ∧
      final.indices 0=rows ∧ final.indices 1=cols ∧ final.indices 16=output ∧ final.indices 17=output+2*rows*cols ∧
      (∀ c<cols,∀ i<rows,complexWord final.memory output (rows*c+i)=complexWord s.memory source (cols*i+c)) ∧
      (∀ x,(x<output ∨ output+2*rows*cols≤x) → final.memory x=s.memory x) ∧
      (∀ r,3260≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  have hStartInput : Inputs rows cols source output start :=
    ⟨hInput.rowCount,hInput.columnCount,hInput.sourceBase,hInput.outputBase⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hRows,hCols,hOutput,hEnd,hWords,hMemory,hIndices,hRegisters⟩ :=
    transposeProgram_correct rows cols source output hSeparate start rfl hStartInput
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before transposeProgram after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before transposeProgram after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hRows,hCols,hOutput,hEnd,hWords,hMemory,hIndices,hRegisters⟩

end NLAOrdinaryRectangularTransposeCaller
