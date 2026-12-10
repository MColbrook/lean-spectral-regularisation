module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedWholeWork

@[expose] public section

/-! The top-level completion point charges its two real control transitions
before observing halt, retaining the closed recurrence clock. Recursive child completion itself is not halt. -/

noncomputable section
namespace NLAPolynomialHalfGcdTimedTop
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec
attribute [local irreducible] rootProgram address blockLengths

theorem top_halted_timed (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hCursor : initial.indices 1590 = 0) :
    ∃ ticks done final,NodeRun radix B f g initial ticks done ∧
      execute (rootProgram radix) (ticks+2) initial = some final ∧ Halted (rootProgram radix) final ∧
      final.pc = address radix 22 ∧ final.memory = done.memory ∧ final.registers = done.registers ∧
      (∀ i,i ≠ 1550 → final.indices i = done.indices i) ∧
      ticks+2 ≤ NLAPolynomialHalfGcdClockTree.clockTree radix B (f.natDegree+1)+2 := by
  obtain ⟨ticks,done,run,cost⟩ := NLAPolynomialHalfGcdTimedWhole.timed_node_run radix B hk f g initial input
  have cursor : done.indices 1590 = 0 := run.completed.cursor.trans hCursor
  let final : MachineState := {done with pc := address radix 22,indices := Function.update done.indices 1550 0}
  have finish : execute (rootProgram radix) 2 done = some final := by
    simpa only [cursor,Nat.lt_irrefl,ite_false] using completed_execute radix done run.completed.pc
  have all := NLAScalarTrialSelector.execute_trans _ ticks 2 initial done final run.execution finish
  refine ⟨ticks,done,final,run,all,root_halted radix final rfl,rfl,rfl,rfl,?_,by omega⟩
  intro i hi
  exact Function.update_of_ne hi _ _

theorem top_in_caller_timed (before after : Program) (stop : Instruction)
    (radix B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length)
    (input : NodeInputs radix B f g {initial with pc := 0}) (hCursor : initial.indices 1590 = 0) :
    ∃ ticks done final,NodeRun radix B f g {initial with pc := 0} ticks done ∧
      execute (embedProgram before (rootProgram radix) after stop) (ticks+2) initial = some final ∧
      (embedProgram before (rootProgram radix) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address radix 22 ∧ final.memory = done.memory ∧ final.registers = done.registers ∧
      (∀ i,i ≠ 1550 → final.indices i = done.indices i) ∧
      ticks+2 ≤ NLAPolynomialHalfGcdClockTree.clockTree radix B (f.natDegree+1)+2 := by
  obtain ⟨ticks,done,final,run,execution,halted,pc,memory,registers,indices,cost⟩ := top_halted_timed radix B hk f g
    {initial with pc := 0} input hCursor
  have start : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have trace := embedProgram_execute before (rootProgram radix) after stop (ticks+2) {initial with pc := 0} final execution
  rw [start] at trace
  exact ⟨ticks,done,relocateState before.length final,run,trace,
    embedProgram_halt_target before (rootProgram radix) after stop final halted,
    by simp only [relocateState,pc],memory,registers,indices,cost⟩

end NLAPolynomialHalfGcdTimedTop
end
