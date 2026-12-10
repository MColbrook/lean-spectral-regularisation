module

public import SpectralRegularisation.Implementation.AdjugateMinorExecutionWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorCaller
open DeterministicSpectralRegularisation NLAAdjugateMinorProgram NLAAdjugateMinorAlgebra
open NLAAdjugateMinorExecution

theorem minorProgram_in_caller (before after : Program) (stop : Instruction)
 (k source output deletedRow deletedCol : ℕ) (s : MachineState)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k)
 (hSep : source+2*k*k ≤ output) (hp : s.pc=before.length)
 (h0 : s.indices 0=k) (h1 : s.indices 1=deletedRow) (h2 : s.indices 2=deletedCol)
 (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 ∃ ticks final,execute (embedProgram before batchProgram after stop) ticks s=some final ∧
 (embedProgram before batchProgram after stop)[final.pc]?=some stop ∧
 ticks ≤ 100*(k+1)^2 ∧ final.indices 0=k-1 ∧ final.indices 15=output ∧
 final.indices 16=output+2*((k-1)*(k-1)) ∧
 matrixWords final.memory output (k-1)=minorWords s.memory source (k-1) deletedRow deletedCol ∧
 (∀ x,x<output ∨ output+2*((k-1)*(k-1)) ≤ x → final.memory x=s.memory x) ∧
 (∀ i,52100 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 let initial : MachineState:={s with pc:=0}
 obtain ⟨ticks,u,he,hh,ht,hc,ho,hen,hw,hm,hi,hr⟩:=minorProgram_correct k source output
  deletedRow deletedCol initial hk hdR hdC hSep rfl h0 h1 h2 h15 h16
 have hStart : relocateState before.length initial=s := by
  cases s
  simp_all only [initial,relocateState,Nat.add_zero]
 have hec:=embedProgram_execute before batchProgram after stop ticks initial u he
 rw [hStart] at hec
 refine ⟨ticks,relocateState before.length u,hec,
  embedProgram_halt_target before batchProgram after stop u hh,ht,hc,ho,hen,hw,hm,hi,hr⟩

end NLAAdjugateMinorCaller
end
