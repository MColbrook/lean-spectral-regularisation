module

/- The same complete ordinary zero-prefix program in arbitrary callers,
   with its length derived from the actual stored coefficient hull. -/
public import SpectralRegularisation.Implementation.ZeroHullPrefixExecutionWork
public import SpectralRegularisation.Implementation.ZeroHullPrefixMemoryWork

@[expose] public section

noncomputable section
namespace NLAZeroHullPrefixCaller
open Polynomial DeterministicSpectralRegularisation NLAZeroHullPrefixControl NLAZeroHullPrefixExecution
open NLAHullWordStack NLAHullIndexShift NLACoefficientHull NLAComputedHullBoundaries
open NLAZeroHullPrefixMemory NLARootRadiusNumerics NLARootRadiusEndpoints
open NLARadiusEndpointBlockWriter (fillPairs)

theorem prefixProgram_in_caller (before after : Program) (stop : Instruction)
    (k m B H L U : ℕ) (hm : 2 ≤ m) (initial : MachineState)
    (hpc : initial.pc = before.length) (hHull : initial.indices 171 = H)
    (hM : initial.indices 195 = m) (hB : initial.indices 197 = B)
    (hL : initial.indices 198 = L) (hU : initial.indices 199 = U)
    (hBottomWord : initial.memory H = (k : ℝ)) :
    ∃ ticks final, execute (embedProgram before prefixProgram after stop) ticks initial = some final ∧
      (embedProgram before prefixProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+78 ∧ final.indices 3507 = k ∧
      final.memory = fillPairs initial.memory L U 0 k 0 ((1+relativeRadiusError m)*threshold B) ∧
      (∀ r, ProtectedIndex r → final.indices r = initial.indices r) ∧
      (∀ r, 225 ≤ r → final.registers r = initial.registers r) ∧
      ticks ≤ 6*k+11*Nat.clog 2 (k+1)+13*Nat.clog 2 (B+4)+53 := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,hk,hmemory,hi,hr,ht⟩ :=
    prefixProgram_correct k m B H L U hm source rfl hHull hM hB hL hU hBottomWord
  have hStart : relocateState before.length source = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before prefixProgram after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before prefixProgram after stop result hh,
    congrArg (before.length+·) hp,hk,hmemory,hi,hr,ht⟩

theorem prefixProgram_from_stored_hull (before after : Program) (stop : Instruction)
    (k m B H L U : ℕ) (hm : 2 ≤ m) (p : ℂ[X])
    (stack : List WordVertex)
    (hComputed : stack.map toLogVertex = (coefficientHull p).map (shift k))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hHull : initial.indices 171 = H) (hM : initial.indices 195 = m)
    (hB : initial.indices 197 = B) (hL : initial.indices 198 = L) (hU : initial.indices 199 = U)
    (hRep : StackRep initial.memory H stack) :
    ∃ ticks final, execute (embedProgram before prefixProgram after stop) ticks initial = some final ∧
      (embedProgram before prefixProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+78 ∧ final.indices 3507 = k ∧
      final.memory = fillPairs initial.memory L U 0 k 0 ((1+relativeRadiusError m)*threshold B) ∧
      (∀ r, ProtectedIndex r → final.indices r = initial.indices r) ∧
      (∀ r, 225 ≤ r → final.registers r = initial.registers r) ∧
      ticks ≤ 6*k+11*Nat.clog 2 (k+1)+13*Nat.clog 2 (B+4)+53 := by
  have hBottom := computed_hull_endsAt p k stack hComputed
  have hWord := stackRep_bottom_word initial.memory H k stack hBottom hRep
  exact prefixProgram_in_caller before after stop k m B H L U hm initial hpc hHull hM hB hL hU hWord

end NLAZeroHullPrefixCaller
end
