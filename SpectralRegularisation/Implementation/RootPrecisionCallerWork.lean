module

/- Fetched-stop caller for the complete executed precision preparation. -/
public import SpectralRegularisation.Implementation.RootPrecisionExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionCaller
open DeterministicSpectralRegularisation NLARootPrecisionProgram NLARootRadiusEndpoints NLARootPrecisionExecution

theorem precisionProgram_in_caller (before after : Program) (stop : Instruction) (m d scale b : ℕ) (hScale : 0<scale)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 4400=m)
    (hD : initial.indices 4404=d) (hS : initial.indices 4405=scale) (hB : initial.indices 4500=b) :
    ∃ ticks final,execute (embedProgram before precisionProgram after stop) ticks initial=some final ∧
      (embedProgram before precisionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ ticks ≤ 13*Nat.clog 2 (precisionB m b+4)+3*Nat.clog 2 (ceilInput d scale)+46 ∧
      final.indices 197=precisionB m b ∧ final.indices 4501=childExponent m d scale b ∧
      final.indices 0=d+1 ∧ final.indices 1=d ∧
      final.registers 0=threshold (precisionB m b) ∧ final.registers 250=threshold (precisionB m b) ∧
      final.registers 251=threshold (precisionB m b)/(100*(scale:ℝ)) ∧
      final.memory=initial.memory ∧ (∀ i∈[15,17],final.indices i=initial.indices i) ∧
      (∀ i, 4520 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → final.registers i=initial.registers i)  := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hPaper,hChild,hCount,hDegree,hEta0,hEta250,hAccuracy,
      hMemory,hInputs,hHigh,hReal⟩ := precisionProgram_correct m d scale b hScale start rfl hM hD hS hB
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before precisionProgram after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before precisionProgram after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hPaper,hChild,hCount,hDegree,hEta0,hEta250,hAccuracy,
    hMemory,hInputs,hHigh,hReal⟩

end NLARootPrecisionCaller
end
