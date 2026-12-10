module

public import SpectralRegularisation.Implementation.AdjugateExecutionWork

@[expose] public section

noncomputable section
namespace NLAAdjugateCaller
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateContract NLAAdjugateExecution

theorem adjugateProgram_in_caller (before after : Program) (stop : Instruction)
 (k source output : ℕ) (s : MachineState) (hp : s.pc=before.length)
 (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute (embedProgram before adjugateProgram after stop) ticks s=some final ∧
 (embedProgram before adjugateProgram after stop)[final.pc]?=some stop ∧
 ticks ≤ 1000*(k+1)^5 ∧ Result k source output s final := by
 let initial : MachineState:={s with pc:=0}
 obtain ⟨ticks,u,he,hh,ht,hResult⟩:=adjugateProgram_correct k source output initial rfl h0 h15 h16 hSep
 have hStart : relocateState before.length initial=s := by
  cases s
  simp_all only [initial,relocateState,Nat.add_zero]
 have hec:=embedProgram_execute before adjugateProgram after stop ticks initial u he
 rw [hStart] at hec
 refine ⟨ticks,relocateState before.length u,hec,
  embedProgram_halt_target before adjugateProgram after stop u hh,ht,?_⟩
 exact ⟨hResult.order,hResult.outputBase,hResult.outputEnd,hResult.workspaceEnd,hResult.table,
  hResult.empty,hResult.positive,hResult.memoryFrame,hResult.indexFrame,hResult.realFrame⟩

end NLAAdjugateCaller
end
