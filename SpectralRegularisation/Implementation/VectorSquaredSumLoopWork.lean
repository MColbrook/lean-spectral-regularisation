module

public import SpectralRegularisation.Implementation.VectorSquaredSumInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorSquaredSumLoop
open DeterministicSpectralRegularisation NLAVectorSquaredSumProgram NLAVectorSquaredSumData
open NLAVectorSquaredSumInvariant

structure Result (count source stride : ℕ) (initial final : MachineState) : Prop where
  sum : final.registers 64=value count stride source initial.memory
  memory : final.memory=initial.memory
  indices : ∀i,(i<59100 ∨ 59106 ≤ i) → final.indices i=initial.indices i
  reals : ∀i,(i<64 ∨ 67 ≤ i) → final.registers i=initial.registers i

theorem loop_remaining (remaining j count source stride : ℕ) (initial state : MachineState)
    (h : Invariant count source stride j initial state) (hCount : j+remaining=count) :
    ∃final,execute squaredSumProgram (10*remaining+1) state=some final ∧
      final.pc=16 ∧ Result count source stride initial final := by
  induction remaining generalizing j state with
  | zero =>
    have hj : j=count := by omega
    have hguard : ¬state.indices 59100<state.indices 59000 := by rw [h.counter,h.count_eq,hj];omega
    refine ⟨endingState state,ending_execution state h.pc hguard,rfl,?_,h.memory,h.indices,h.reals⟩
    simpa only [endingState,hj] using h.sum
  | succ remaining ih =>
    have hguard : state.indices 59100<state.indices 59000 := by rw [h.counter,h.count_eq];omega
    have he:=iteration_execution state h.pc hguard h.one
    have hi:=iteration_invariant count source stride j initial state h
    obtain ⟨final,ht,hp,result⟩:=ih (j+1) (iterationState state) hi (by omega)
    refine ⟨final,?_,hp,result⟩
    rw [show 10*(remaining+1)+1=10+(10*remaining+1) by omega,execute_add,he,Option.bind_some]
    exact ht

theorem squaredSumProgram_correct (count source stride : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Inputs count source stride initial) :
    ∃final,execute squaredSumProgram (7+10*count) initial=some final ∧
      Halted squaredSumProgram final ∧ final.pc=16 ∧ Result count source stride initial final := by
  have hi:=initial_invariant count source stride initial h
  obtain ⟨final,he,hpc,result⟩:=loop_remaining count 0 count source stride initial (initialState initial) hi (by omega)
  refine ⟨final,?_,?_,hpc,result⟩
  · rw [show 7+10*count=6+(10*count+1) by omega,execute_add,initial_execution initial hp,Option.bind_some]
    exact he
  · simp [Halted,squaredSumProgram,hpc]

theorem squaredSumProgram_in_caller (before after : Program) (stop : Instruction)
    (count source stride : ℕ) (state : MachineState) (hp : state.pc=before.length)
    (h : Inputs count source stride state) :
    ∃final,execute (embedProgram before squaredSumProgram after stop) (7+10*count) state=some final ∧
      (embedProgram before squaredSumProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+16 ∧ Result count source stride state final := by
  let start : MachineState:={state with pc:=0}
  have hs : Inputs count source stride start := ⟨h.count_eq,h.source_eq,h.stride_eq⟩
  obtain ⟨result,he,hh,hpc,hresult⟩:=squaredSumProgram_correct count source stride start rfl hs
  have hStart : relocateState before.length start=state := by
    change {state with pc:=before.length+0}=state
    rw [Nat.add_zero,←hp]
  have hemb:=embedProgram_execute before squaredSumProgram after stop (7+10*count) start result he
  rw [hStart] at hemb
  exact ⟨relocateState before.length result,hemb,embedProgram_halt_target before squaredSumProgram after stop result hh,
    congrArg (before.length+·) hpc,hresult.sum,hresult.memory,hresult.indices,hresult.reals⟩

end NLAVectorSquaredSumLoop
