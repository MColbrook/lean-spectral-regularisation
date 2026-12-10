module

/- Actual gap scan followed by the three field instructions computing
   its midpoint. The intervening return copy is charged as a fourth step. -/
public import SpectralRegularisation.Implementation.AnnulusGapScanMachineWork
public import SpectralRegularisation.Implementation.AnnulusMidpointMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapCircleProgram
open DeterministicSpectralRegularisation NLAAnnulusGapScanMachine NLAAnnulusMidpointMachine

def gapPrefix : Program :=
  gapProgram.map
    (relocateInstruction 0 (.copy 0 0 gapProgram.length))

def circleProgram : Program :=
  embedProgram [] gapProgram
    (midpointProgram.map (relocateInstruction gapProgram.length .halt))
    (.copy 0 0 gapProgram.length)

theorem gapPrefix_length :
    (gapPrefix).length=gapProgram.length := by
  simp [gapPrefix]

theorem circleProgram_eq :
    circleProgram=embedProgram (gapPrefix) midpointProgram [] .halt := by
  simp [circleProgram,embedProgram,gapPrefix]

theorem circleProgram_length :
    (circleProgram).length=gapProgram.length+4 := by
  simp [circleProgram,embedProgram,midpointProgram_length]

theorem circleProgram_size : circleProgram.length=20 := by
  norm_num [circleProgram_length,NLAAnnulusGapScanMachine.gapProgram_length]

theorem finish_gap (initial result : MachineState) (ticks : ℕ)
    (hRun : execute gapProgram ticks initial=some result)
    (hHalt : Halted gapProgram result) :
    ∃ final,execute (circleProgram) (ticks+4) initial=some final ∧
      Halted (circleProgram) final ∧
      final.pc=gapProgram.length+3 ∧
      final.registers 2=(result.registers 0+result.registers 1)/2 ∧
      final.memory=result.memory ∧ final.indices=result.indices ∧
      (∀ i,i≠2 → i≠3 → final.registers i=result.registers i) := by
  have hZero (s : MachineState) : relocateState 0 s=s := by
    simp [relocateState]
  let after := midpointProgram.map (relocateInstruction gapProgram.length .halt)
  let stop : Instruction := .copy 0 0 gapProgram.length
  have hQuery := embedProgram_execute [] gapProgram after stop ticks initial result hRun
  simp only [List.length_nil,hZero] at hQuery
  have hFetch := embedProgram_halt_target [] gapProgram after stop result hHalt
  simp only [List.length_nil,hZero] at hFetch
  let ready : MachineState := {result with pc:=gapProgram.length}
  have hReturn : execute (circleProgram) 1 result=some ready := by
    change execute (embedProgram [] gapProgram after stop) 1 result=some ready
    simp [execute,step,hFetch,stop,ready,Function.update_eq_self]
  obtain ⟨final,hMid,hStop,hPc,hValue,hMemory,hIndices,hRegisters⟩ :=
    midpointProgram_in_caller (gapPrefix) [] .halt ready
      (by simp [ready,gapPrefix_length])
  rw [←circleProgram_eq] at hMid hStop
  have hFull : execute (circleProgram) (ticks+4) initial=some final := by
    rw [show ticks+4=ticks+1+3 by omega,execute_add,execute_add]
    change ((execute (embedProgram [] gapProgram after stop) ticks initial).bind
      (execute (circleProgram) 1)).bind (execute (circleProgram) 3)=some final
    rw [hQuery,Option.bind_some,hReturn,Option.bind_some,hMid]
  exact ⟨final,hFull,hStop,by simpa only [gapPrefix_length] using hPc,
    hValue,hMemory,hIndices,hRegisters⟩

end NLAAnnulusGapCircleProgram
end
