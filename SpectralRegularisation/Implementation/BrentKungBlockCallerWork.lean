module

public import SpectralRegularisation.Implementation.BrentKungBlockExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungBlockCaller
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
open NLABrentKungBlockProgram NLABrentKungBlockSetup NLABrentKungBlockMemory
open NLABrentKungBlockExecution NLAMatrixMemoryRefinement

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (backend : UniformBackend) (k e a b output arena : ℕ) (hk : 0 < k)
    (hA : a+2*k*e ≤ arena) (hB : b+2*e*k ≤ arena) (hOutput : output+2*(k*k) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length)
    (hK : initial.indices 0=k) (hE : initial.indices 1=e)
    (hLeft : initial.indices 15=a) (hRight : initial.indices 16=b)
    (hDestination : initial.indices 17=output) (hArena : initial.indices 18=arena) :
    ∃ ticks final, execute (embedProgram before (rootProgram backend) after stop) ticks initial=some final ∧
      (embedProgram before (rootProgram backend) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 17 ∧ (ticks:ℝ) ≤ blockClock backend k e ∧
      readMatrix final.memory output k=readRect initial.memory a k e*readRect initial.memory b e k ∧
      final.indices 0=k ∧ final.indices 1=e ∧ final.indices 16=output ∧
      final.indices 9020=workspaceEnd backend k arena ∧
      (∀ x, (x < output ∨ output+2*(k*k) ≤ x) →
        (x < arena ∨ workspaceEnd backend k arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ i, 9050 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hValue,hCountK,hCountE,hReturned,hWork,hMemory,hIndices,hRegisters⟩ :=
    rootProgram_correct backend k e a b output arena hk hA hB hOutput source rfl hK hE hLeft hRight hDestination hArena
  have hStart : relocateState before.length source=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (rootProgram backend) after stop ticks source result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (rootProgram backend) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hValue,hCountK,hCountE,hReturned,hWork,hMemory,hIndices,hRegisters⟩

end NLABrentKungBlockCaller
