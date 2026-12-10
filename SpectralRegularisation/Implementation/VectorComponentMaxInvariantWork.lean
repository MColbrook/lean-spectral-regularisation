module

public import SpectralRegularisation.Implementation.VectorComponentMaxEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorComponentMaxInvariant
open DeterministicSpectralRegularisation NLAVectorComponentMax
open NLAVectorComponentMaxProgram NLAVectorComponentMaxEffects

structure Invariant (count source stride j : ℕ) (initial state : MachineState) : Prop where
  pc : state.pc=8
  countWord : state.indices 59000=count
  counter : state.indices 59500=j
  cursor : state.indices 59501=source+2*stride*j
  step : state.indices 59502=2*stride
  one : state.indices 59504=1
  two : state.indices 59505=2
  maximumWord : state.registers 70=maximum j stride source initial.memory
  square : state.registers 71=(state.registers 70)^2
  zero : state.registers 76=0
  memory : state.memory=initial.memory
  indices : ∀i,i<59500 ∨ 59506 ≤ i → state.indices i=initial.indices i
  reals : ∀i,i<70 ∨ 77 ≤ i → state.registers i=initial.registers i

theorem setup_invariant (count source stride : ℕ) (initial : MachineState)
    (hc : initial.indices 59000=count) (hs : initial.indices 59001=source)
    (hstride : initial.indices 59002=stride) :
    Invariant count source stride 0 initial (setupState initial) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_⟩
  · simpa [setupState] using hc
  · simp [setupState]
  · simp [setupState,hs]
  · simp [setupState,hstride]
  · simp [setupState]
  · simp [setupState]
  · simp [setupState,maximum]
  · simp [setupState]
  · simp [setupState]
  · intro i hi
    simp [setupState,show i≠59500 by omega,show i≠59501 by omega,
      show i≠59502 by omega,show i≠59504 by omega,show i≠59505 by omega]
  · intro i hi
    simp [setupState,show i≠70 by omega,show i≠71 by omega,show i≠76 by omega]

theorem round_invariant (count source stride j : ℕ) (initial state : MachineState)
    (h : Invariant count source stride j initial state) :
    Invariant count source stride (j+1) initial (roundState state) := by
  have hv:=round_values state h.square
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,hv.2,?_,h.memory,?_,?_⟩
  · exact (round_index state 59000 (by decide) (by decide) (by decide)).trans h.countWord
  · rw [round_counter,h.counter]
  · rw [round_cursor,h.cursor,h.step]
    ring
  · exact (round_index state 59502 (by decide) (by decide) (by decide)).trans h.step
  · exact (round_index state 59504 (by decide) (by decide) (by decide)).trans h.one
  · exact (round_index state 59505 (by decide) (by decide) (by decide)).trans h.two
  · rw [hv.1,h.maximumWord,h.memory,h.cursor]
    rfl
  · exact (round_registers state 76 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h.zero
  · intro i hi
    exact (round_index state i (by omega) (by omega) (by omega)).trans (h.indices i hi)
  · intro i hi
    exact (round_registers state i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).trans (h.reals i hi)

structure Result (count source stride : ℕ) (initial final : MachineState) : Prop where
  maximumWord : final.registers 70=|maximum count stride source initial.memory|
  square : final.registers 71=(maximum count stride source initial.memory)^2
  countWord : final.indices 59000=count
  counter : final.indices 59500=count
  memory : final.memory=initial.memory
  indices : ∀i,i<59500 ∨ 59506 ≤ i → final.indices i=initial.indices i
  reals : ∀i,i<70 ∨ 77 ≤ i → final.registers i=initial.registers i

theorem ending_result (count source stride : ℕ) (initial state : MachineState)
    (h : Invariant count source stride count initial state) :
    Result count source stride initial (endingState state) := by
  refine ⟨?_,?_,h.countWord,h.counter,h.memory,h.indices,?_⟩
  · simpa [endingState] using congrArg abs h.maximumWord
  · simpa [endingState] using congrArg (fun x : ℝ=>x^2) h.maximumWord
  · intro i hi
    have hf : (endingState state).registers i=state.registers i := by
      simp [endingState,show i≠70 by omega,show i≠71 by omega]
    exact hf.trans (h.reals i hi)

end NLAVectorComponentMaxInvariant
