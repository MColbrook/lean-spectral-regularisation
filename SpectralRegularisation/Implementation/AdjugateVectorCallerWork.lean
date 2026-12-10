module

public import SpectralRegularisation.Implementation.AdjugateVectorExecutionWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorCaller
open DeterministicSpectralRegularisation NLAAdjugateVectorProgram NLAAdjugateVectorContract NLAAdjugateVectorExecution

theorem vectorProgram_in_caller (before after : Program) (stop : Instruction)
 (k source output : ℕ) (s : MachineState) (hp : s.pc=before.length)
 (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute (embedProgram before vectorProgram after stop) ticks s=some final ∧
 (embedProgram before vectorProgram after stop)[final.pc]?=some stop ∧
 ticks ≤ 2000*(k+1)^5 ∧ Result k source output s final := by
 let initial : MachineState:={s with pc:=0}
 obtain ⟨ticks,u,he,hh,ht,hResult⟩:=vectorProgram_correct k source output initial rfl h0 h15 h16 hSep
 have hStart : relocateState before.length initial=s := by
  cases s
  simp_all only [initial,relocateState,Nat.add_zero]
 have hec:=embedProgram_execute before vectorProgram after stop ticks initial u he
 rw [hStart] at hec
 refine ⟨ticks,relocateState before.length u,hec,
  embedProgram_halt_target before vectorProgram after stop u hh,ht,?_⟩
 exact ⟨hResult.order,hResult.outputBase,hResult.rightPointer,hResult.leftPointer,hResult.endPointer,
  hResult.table,hResult.empty,hResult.positive,hResult.column,hResult.row,hResult.memoryFrame,hResult.indexFrame,hResult.realFrame⟩

end NLAAdjugateVectorCaller
end
