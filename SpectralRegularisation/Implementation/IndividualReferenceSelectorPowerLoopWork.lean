module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerStateWork

@[expose] public section

/-! The squaring producer terminates at exactly its first strict upper
comparison. Its depth/table/frontier are outputs, never caller oracles. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPowerLoop
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorPowerMath
  NLAIndividualReferenceSelectorPowerState

structure Result (initial final : MachineState) : Prop where
  depth : final.indices 114181=depthFor (initial.registers 14)
  base : final.indices 114180=tableBase initial
  pointer : final.indices 114182=tableBase initial+depthFor (initial.registers 14)
  frontier : final.indices 31=tableBase initial+depthFor (initial.registers 14)
  power : final.registers 21=powerValue (depthFor (initial.registers 14))
  maximum : final.registers 14=initial.registers 14
  values : ∀ i,i<depthFor (initial.registers 14) → final.memory (tableBase initial+i)=powerValue i
  memory : ∀ a,a<tableBase initial ∨ tableBase initial+depthFor (initial.registers 14) ≤ a → final.memory a=initial.memory a
  metadata : ∀ i,i≠31 → ProtectedIndex i → final.indices i=initial.indices i
  reals : ∀ i,i≠21 → final.registers i=initial.registers i

theorem iterate (initial : MachineState) (remaining : ℕ) :
    ∀ (j : ℕ) (before : MachineState),j+remaining ≤ depthFor (initial.registers 14) →
      before.pc=6 → Cache initial j before →
      ∃ after,execute powerProgram (5*remaining) before=some after ∧ after.pc=6 ∧
        Cache initial (j+remaining) after := by
  induction remaining with
  | zero =>
    intro j before _ hp h
    exact ⟨before,rfl,hp,h⟩
  | succ remaining ih =>
    intro j before hCount hp h
    have hj : j<depthFor (initial.registers 14) := by omega
    have hGuard : before.registers 21 ≤ before.registers 14 := by
      rw [h.power,h.maximum]
      exact NLAIndividualReferenceSelectorPowerMath.depth_before _ j hj
    have he:=loop_step_execute before hp h.one hGuard
    obtain ⟨after,heRest,hpc,hAfter⟩:=ih (j+1) (nextState before) (by omega) rfl (cache_next h)
    refine ⟨after,?_,hpc,?_⟩
    · rw [show 5*(remaining+1)=5+5*remaining by omega,execute_add,he,Option.bind_some]
      exact heRest
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hAfter

theorem finish_result (initial middle : MachineState)
    (h : Cache initial (depthFor (initial.registers 14)) middle) : Result initial (finished middle) := by
  constructor
  · simpa only [finished,Function.update_apply,show (114181:ℕ)≠31 by decide,if_false] using h.depth
  · simpa only [finished,Function.update_apply,show (114180:ℕ)≠31 by decide,if_false] using h.base
  · simpa only [finished,Function.update_apply,show (114182:ℕ)≠31 by decide,if_false] using h.pointer
  · simpa only [finished,Function.update_self] using h.pointer
  · exact h.power
  · exact h.maximum
  · intro i hi
    change middle.memory (tableBase initial+i)=powerValue i
    rw [h.memory]
    exact memoryAfter_value initial.memory (tableBase initial) (depthFor (initial.registers 14)) i hi
  · intro a ha
    change middle.memory a=initial.memory a
    rw [h.memory]
    exact memoryAfter_frame initial.memory (tableBase initial) (depthFor (initial.registers 14)) a ha
  · intro i hi hProtected
    simpa only [finished,Function.update_apply,hi,if_false] using h.metadata i hProtected
  · exact h.reals

theorem program_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ final,execute powerProgram (5*depthFor (initial.registers 14)+8) initial=some final ∧
      Halted powerProgram final ∧ Result initial final := by
  obtain ⟨middle,heM,hpc,h⟩:=iterate initial (depthFor (initial.registers 14)) 0
    (initialized initial) (by omega) rfl (initialize_cache initial)
  simp only [Nat.zero_add] at h
  have hGuard : middle.registers 14<middle.registers 21 := by
    rw [h.maximum,h.power]
    exact NLAIndividualReferenceSelectorPowerMath.depth_upper _
  have heF:=finish_execute middle hpc h.zero hGuard
  refine ⟨finished middle,?_,program_halted middle,finish_result initial middle h⟩
  rw [show 5*depthFor (initial.registers 14)+8=6+(5*depthFor (initial.registers 14)+2) by omega,
    execute_add,initialize_execute initial hp,Option.bind_some,execute_add,heM,Option.bind_some]
  exact heF

end NLAIndividualReferenceSelectorPowerLoop
end
