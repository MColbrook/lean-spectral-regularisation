module

public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLARealWordSubtract
open DeterministicSpectralRegularisation

/-- Ordinary wordwise subtraction: count0, left15, right16, output17.
The same code handles interleaved rectangular complex arrays. -/
def subtractProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 6 0 3,
  .indexAdd 3 15 6 4,.indexAdd 4 16 6 5,.indexAdd 5 17 6 6,
  .indexBranchLT 1 0 7 15,
  .read 0 3 8,.read 1 4 9,.sub 2 0 1 10,.write 5 2 11,
  .indexAdd 3 3 2 12,.indexAdd 4 4 2 13,.indexAdd 5 5 2 14,
  .indexAdd 1 1 2 6,.halt]

def bodyResult (s : MachineState) : MachineState := {s with
  pc := 14
  registers := Function.update (Function.update (Function.update s.registers 0
    (s.memory (s.indices 3))) 1 (s.memory (s.indices 4))) 2
    (s.memory (s.indices 3)-s.memory (s.indices 4))
  indices := Function.update (Function.update (Function.update s.indices 3
    (s.indices 3+1)) 4 (s.indices 4+1)) 5 (s.indices 5+1)
  memory := Function.update s.memory (s.indices 5)
    (s.memory (s.indices 3)-s.memory (s.indices 4))}

def ready (s : MachineState) : MachineState := {s with
  pc := 6
  indices := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 1 0) 2 1) 6 0)
      3 (s.indices 15)) 4 (s.indices 16)) 5 (s.indices 17)}

structure Invariant (count left right output : ℕ) (original : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 0 = count
  counter_eq : s.indices 1 = j
  one : s.indices 2 = 1
  left_pointer : s.indices 3 = left+j
  right_pointer : s.indices 4 = right+j
  output_pointer : s.indices 5 = output+j
  memory_eq : s.memory = memoryBlockWrite original output j (fun i => original (left+i)-original (right+i))

theorem body_execute (s : MachineState) (hp : s.pc = 7) (hOne : s.indices 2 = 1) :
    execute subtractProgram 7 s = some (bodyResult s) := by
  simp [execute,step,subtractProgram,hp,hOne,bodyResult]

theorem setup_execute (s : MachineState) (hp : s.pc = 0) :
    execute subtractProgram 6 s = some (ready s) := by
  simp [execute,step,subtractProgram,hp,ready]

theorem source_word (count source output j written : ℕ) (original : ℕ → ℝ) (f : ℕ → ℝ)
    (hj : j < count) (hWritten : written ≤ count)
    (hSeparate : output+count ≤ source ∨ source+count ≤ output) :
    memoryBlockWrite original output written f (source+j) = original (source+j) := by
  apply memoryBlockWrite_outside
  rcases hSeparate with h|h
  · right;omega
  · left;omega

theorem body_invariant (count left right output j : ℕ) (original : ℕ → ℝ)
    (hj : j < count) (s : MachineState) (h : Invariant count left right output original j s)
    (hLeft : output+count ≤ left ∨ left+count ≤ output)
    (hRight : output+count ≤ right ∨ right+count ≤ output) :
    Invariant count left right output original (j+1)
      (countedLoopBump (bodyResult s) 1 2 6) := by
  have hL : s.memory (s.indices 3) = original (left+j) := by
    rw [h.left_pointer,h.memory_eq]
    exact source_word count left output j j original _ hj (by omega) hLeft
  have hR : s.memory (s.indices 4) = original (right+j) := by
    rw [h.right_pointer,h.memory_eq]
    exact source_word count right output j j original _ hj (by omega) hRight
  constructor
  · simpa [countedLoopBump,bodyResult] using h.count_eq
  · simp [countedLoopBump,bodyResult,h.counter_eq,h.one]
  · simpa [countedLoopBump,bodyResult] using h.one
  · simp [countedLoopBump,bodyResult,h.left_pointer,Nat.add_assoc]
  · simp [countedLoopBump,bodyResult,h.right_pointer,Nat.add_assoc]
  · simp [countedLoopBump,bodyResult,h.output_pointer,Nat.add_assoc]
  · change Function.update s.memory (s.indices 5)
      (s.memory (s.indices 3)-s.memory (s.indices 4)) = _
    rw [h.output_pointer,hL,hR,h.memory_eq,memoryBlockWrite_succ]

/-- Actual fixed16-entry field/index program. The only input data are count,
bases and ordinary memory words. Both input intervals are preserved by the
explicit output separation promises, including count0. -/
theorem subtractProgram_correct (count left right output : ℕ) (s : MachineState)
    (hp : s.pc = 0) (hCount : s.indices 0 = count) (hLeftBase : s.indices 15 = left)
    (hRightBase : s.indices 16 = right) (hOutputBase : s.indices 17 = output)
    (hLeft : output+count ≤ left ∨ left+count ≤ output)
    (hRight : output+count ≤ right ∨ right+count ≤ output) :
    ∃ ticks final, execute subtractProgram ticks s = some final ∧ Halted subtractProgram final ∧
      final.pc = 15 ∧ ticks ≤ 9*count+7 ∧
      (∀ i < count, final.memory (output+i) = s.memory (left+i)-s.memory (right+i)) ∧
      (∀ x, x < output ∨ output+count ≤ x → final.memory x = s.memory x) ∧
      final.indices 0 = count ∧ (∀ i, 7 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i = s.registers i) := by
  have hInv : Invariant count left right output s.memory 0 (ready s) := by
    constructor <;> simp [ready,hCount,hLeftBase,hRightBase,hOutputBase,memoryBlockWrite_zero]
  have hBody (j : ℕ) (state : MachineState) (hj : j < count) (hpc : state.pc = 6)
      (hCounter : state.indices 1 = j) (hLimit : state.indices 0 = count)
      (hOne : state.indices 2 = 1) (h : Invariant count left right output s.memory j state) :
      ∃ t result, execute subtractProgram t {state with pc := 7} = some result ∧ t ≤ 7 ∧
        result.pc = 14 ∧ result.indices 1 = j ∧ result.indices 0 = count ∧
        result.indices 2 = 1 ∧ Invariant count left right output s.memory (j+1)
          (countedLoopBump result 1 2 6) := by
    refine ⟨7,bodyResult state,?_,by decide,rfl,?_,?_,?_,body_invariant count left right output j s.memory hj state h hLeft hRight⟩
    · exact body_execute {state with pc := 7} rfl hOne
    · simpa [bodyResult] using hCounter
    · simpa [bodyResult] using hLimit
    · simpa [bodyResult] using hOne
  obtain ⟨t,final,he,hpc,hCounter,hLimit,hOne,hFinal,ht⟩ :=
    countedLoop_execution subtractProgram 1 0 2 6 7 14 15 count 7
      (by decide) (by decide) (by rfl) (by rfl)
      (Invariant count left right output s.memory) hBody count 0 (ready s)
      (by omega) rfl (by simp [ready]) (by simp [ready,hCount]) (by simp [ready]) hInv
  have heAll : execute subtractProgram (6+t) s = some final := by
    rw [execute_add,setup_execute s hp,Option.bind_some,he]
  refine ⟨6+t,final,heAll,?_,hpc,by omega,?_,?_,hLimit,?_,?_⟩
  · change subtractProgram[final.pc]? = some .halt
    rw [hpc];rfl
  · intro i hi
    rw [show final.memory = memoryBlockWrite s.memory output count (fun i => s.memory (left+i)-s.memory (right+i)) from hFinal.memory_eq]
    exact memoryBlockWrite_inside _ _ _ _ i hi
  · intro x hx
    rw [show final.memory = memoryBlockWrite s.memory output count (fun i => s.memory (left+i)-s.memory (right+i)) from hFinal.memory_eq]
    exact memoryBlockWrite_outside _ _ _ _ x hx
  · exact execute_keeps_large_indices subtractProgram 7 (6+t) s final (by rfl) heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals subtractProgram 3 (6+t) s final (by rfl) heAll

end NLARealWordSubtract
