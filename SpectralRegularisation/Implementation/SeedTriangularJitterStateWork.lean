module

public import SpectralRegularisation.Implementation.SeedTriangularJitterProgramWork
public import SpectralRegularisation.Implementation.SeedTriangularJitterMemoryWork

@[expose] public section

/-! Exact loop state for the actual in-place diagonal shift. The input
matrix need not be triangular or ordered; those are later mathematical uses. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterState
open DeterministicSpectralRegularisation NLASeedTriangularJitterProgram
  NLASeedTriangularJitterMemory

structure Invariant (initial current : MachineState) (j : ℕ) : Prop where
  pc : current.pc=8
  count : current.indices 100000=initial.indices 100000
  base : current.indices 100001=initial.indices 100001
  counter : current.indices 100100=j
  one : current.indices 100191=1
  pointer : current.indices 100101=diagonalAddress (initial.indices 100000) (initial.indices 100001) j
  stride : current.indices 100103=2*initial.indices 100000+2
  accumulator : current.registers 191=(j:ℝ)*initial.registers 190
  step : current.registers 190=initial.registers 190
  memory : current.memory=shiftedMemory (initial.indices 100000) (initial.indices 100001)
    (initial.registers 190) j initial.memory

theorem Invariant.pc_reset {initial current : MachineState} {j : ℕ} (h : Invariant initial current j) :
    Invariant initial {current with pc:=8} j :=
  ⟨rfl,h.count,h.base,h.counter,h.one,h.pointer,h.stride,h.accumulator,h.step,h.memory⟩

theorem initial_invariant (initial : MachineState) : Invariant initial (ready initial) 0 := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [ready,diagonalAddress,shiftedMemory]

theorem next_invariant {initial current : MachineState} {j : ℕ} (h : Invariant initial current j) :
    Invariant initial (bodyResult current) (j+1) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [bodyResult] using h.count
  · simpa [bodyResult] using h.base
  · simp [bodyResult,h.counter,h.one]
  · simpa [bodyResult] using h.one
  · simp [bodyResult,h.pointer,h.stride,diagonalAddress_next]
  · simpa [bodyResult] using h.stride
  · simp [bodyResult,h.accumulator,h.step,Nat.cast_add,Nat.cast_one]
    ring
  · simpa [bodyResult] using h.step
  · change Function.update current.memory (current.indices 100101)
      (current.memory (current.indices 100101)+current.registers 191)=_
    rw [h.pointer,h.memory,h.accumulator]
    simp only [shiftedMemory,
      shiftedMemory_unprocessed _ _ _ j j initial.memory le_rfl]

theorem index_write_regions : diagonalShiftProgram.all (fun inst=>
    match inst.indexDestination with
    | none=>true
    | some d=>decide (100100 ≤ d ∧ d < 100193))=true := by decide

theorem keeps_protected_index (i : ℕ) (hi : i < 100100 ∨ 100193 ≤ i) :
    programKeepsIndex diagonalShiftProgram i := by
  apply List.all_eq_true.mpr
  intro inst hm
  have hg:=(List.all_eq_true.mp index_write_regions) inst hm
  apply decide_eq_true
  cases hd : inst.indexDestination with
  | none=>simp [hd]
  | some d=>
    have hr : 100100 ≤ d ∧ d < 100193 := by
      simpa only [hd,decide_eq_true_eq] using hg
    simp only [hd,ne_eq,Option.some.injEq]
    omega

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow diagonalShiftProgram 193 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execution_frames (ticks : ℕ) (initial final : MachineState)
    (he : execute diagonalShiftProgram ticks initial=some final) :
    (∀ i,i < 100100 ∨ 100193 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,193 ≤ i → final.registers i=initial.registers i) := by
  constructor
  · intro i hi
    exact execute_keeps_index diagonalShiftProgram i ticks initial final (keeps_protected_index i hi) he
  · exact NLARealRegisterFrames.execute_keeps_large_reals diagonalShiftProgram 193 ticks initial final real_writes he

end NLASeedTriangularJitterState
end
