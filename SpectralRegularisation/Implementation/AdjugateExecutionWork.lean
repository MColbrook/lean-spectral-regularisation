module

public import SpectralRegularisation.Implementation.AdjugateTableExecutionWork
public import SpectralRegularisation.Implementation.AdjugateTailExecutionWork
public import SpectralRegularisation.Implementation.AdjugateContractWork
public import SpectralRegularisation.Implementation.AdjugateClockWork

@[expose] public section

noncomputable section
namespace NLAAdjugateExecution
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateContract
open NLAAdjugateTableExecution NLAAdjugateTailExecution NLAAdjugateClock

theorem adjugateProgram_correct (k source output : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ Halted adjugateProgram final ∧
 ticks ≤ 1000*(k+1)^5 ∧ Result k source output s final := by
 obtain ⟨t0,a,he0,hpa,ht0,hA,hTable⟩:=table_execute k source output s hp h0 h15 h16 hSep
 obtain ⟨t1,final,he1,hh,ht1,hTail⟩:=tail_execute k source output a hpa hA.static
 have hex : execute adjugateProgram (t0+t1) s=some final := by
  rw [execute_add,he0,Option.bind_some]
  exact he1
 have ht : t0+t1 ≤ wholeBudget k := by unfold wholeBudget;omega
 refine ⟨t0+t1,final,hex,hh,ht.trans (wholeBudget_le_fifth k),?_⟩
 refine ⟨hTail.order,hTail.outputBase,hTail.outputEnd,hTail.workspaceEnd,?_,hTail.empty,hTail.positive,?_,?_,?_⟩
 · simpa only [hTail.memory] using hTable
 · intro x hx
   exact (congrFun hTail.memory x).trans (hA.memoryFrame x hx)
 · intro i hi
   exact (hTail.indexFrame i hi).trans (hA.indexFrame i hi)
 · intro i hi
   exact (hTail.realFrame i hi).trans (hA.realFrame i hi)

end NLAAdjugateExecution
end
