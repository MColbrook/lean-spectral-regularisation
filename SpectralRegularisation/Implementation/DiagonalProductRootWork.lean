module

public import SpectralRegularisation.Implementation.DiagonalProductOuterWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductRoot
open DeterministicSpectralRegularisation NLADiagonalProductProgram
  NLADiagonalProductInner NLADiagonalProductRows NLADiagonalProductOuter

def ready (s : MachineState) : MachineState := {s with
  pc := 5
  indices := Function.update (Function.update (Function.update (Function.update
    (Function.update s.indices 2011 1) 2013 2) 2012 (s.indices 2000*2))
      2014 0) 2018 (s.indices 2003)}

theorem setup_execute (s : MachineState) (hp : s.pc = 0) :
    execute diagonalProgram 5 s = some (ready s) := by
  simp [execute,step,diagonalProgram,hp,ready]

theorem output_word_value (n a b output row : ℕ) (original : ℕ → ℝ) (hRow : row < n) :
    NLAComplexScalarProduct.complexWord
      (memoryBlockWrite original output (2*n) (outputWord original a b n)) (output+2*row) =
      dotPrefix original a b n row n := by
  apply Complex.ext
  · change memoryBlockWrite original output (2*n) (outputWord original a b n) (output+2*row) = _
    rw [memoryBlockWrite_inside _ _ _ _ (2*row) (by omega),outputWord_even]
  · change memoryBlockWrite original output (2*n) (outputWord original a b n) (output+2*row+1) = _
    rw [show output+2*row+1 = output+(2*row+1) by omega,
      memoryBlockWrite_inside _ _ _ _ (2*row+1) (by omega),outputWord_odd]

/-- One fixed 38-entry program computes all diagonal entries from ordinary
interleaved input matrices. The output is disjoint from each complete input;
the two input matrices may overlap. Includes n=0 and arbitrary scratch. -/
theorem diagonalProgram_correct (n a b output : ℕ) (s : MachineState)
    (hp : s.pc = 0) (hN : s.indices 2000 = n) (hA0 : s.indices 2001 = a)
    (hB0 : s.indices 2002 = b) (hOutput : s.indices 2003 = output)
    (hA : output+2*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n ≤ b ∨ b+2*n*n ≤ output) :
    ∃ ticks final, execute diagonalProgram ticks s = some final ∧ Halted diagonalProgram final ∧
      final.pc = 37 ∧ ticks ≤ 18*n*n+15*n+6 ∧
      (∀ row < n, NLAComplexScalarProduct.complexWord final.memory (output+2*row) =
        dotPrefix s.memory a b n row n) ∧
      (∀ x, x < output ∨ output+2*n ≤ x → final.memory x = s.memory x) ∧
      final.indices 2000 = n ∧ final.indices 2001 = a ∧ final.indices 2002 = b ∧
      final.indices 2003 = output ∧ (∀ i, 2020 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hInit : OuterInvariant n a b output s.memory 0 (ready s) := by
    constructor
    · constructor <;> simp [ready,hN,hA0,hB0,hOutput,Nat.mul_comm]
    · simp [ready,memoryBlockWrite_zero]
  obtain ⟨t,final,he,hpc,hInv,ht⟩ := outer_loop n a b output s.memory (ready s) rfl hInit hA hB
  have heAll : execute diagonalProgram (5+t) s = some final := by
    rw [execute_add,setup_execute s hp,Option.bind_some,he]
  refine ⟨5+t,final,heAll,?_,hpc,by nlinarith only [ht],?_,?_,hInv.n_eq,hInv.a_eq,
    hInv.b_eq,hInv.output_eq,?_,?_⟩
  · change diagonalProgram[final.pc]? = some .halt
    rw [hpc];rfl
  · intro row hRow
    rw [show final.memory = memoryBlockWrite s.memory output (2*n) (outputWord s.memory a b n)
      from hInv.memory_eq]
    exact output_word_value n a b output row s.memory hRow
  · intro x hx
    rw [show final.memory = memoryBlockWrite s.memory output (2*n) (outputWord s.memory a b n)
      from hInv.memory_eq]
    exact memoryBlockWrite_outside _ _ _ _ x hx
  · exact execute_keeps_large_indices diagonalProgram 2020 (5+t) s final (by rfl) heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals diagonalProgram 10 (5+t) s final (by rfl) heAll

end NLADiagonalProductRoot
